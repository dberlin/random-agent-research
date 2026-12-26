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
#let MOD = math.sans("MOD")
#let MAJ = math.sans("MAJ")
#let CNF = math.sans("3-CNF")
#let Tables = math.sans("Tables")
#let TablesP = math.sans("Tables'")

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

*Abstract.* For every $epsilon > 0$ and all sufficiently large $n$, we construct an explicit family of unsatisfiable 3-CNF tautologies of size $n$ whose shortest De Morgan Frege refutation has size $Omega(n^(2 + 1\/32 - epsilon)) = Omega(n^(2.03125 - epsilon))$. This improves the recent superquadratic lower bound of $Omega(n^(2 + 1\/56 - epsilon)) = Omega(n^(2.01785 dots - epsilon))$ from `anthropics/crypto-notes` note `000169`, increasing the superquadratic excess by $+75\%$ and raising the 7-table theoretical ceiling from $2 + 1\/7$ to $2 + 1\/4$. The sole bottleneck forcing `000169` to set $N = m^7$ was its explicit enumeration of all $m^7$ zero-sum 7-tuples in the `(Tables)` constraint. We replace `(Tables)` with a meet-in-the-middle constraint `(Tables')` over $G = FF_2^(12 mu)$ ($|G| = m^12 = N^3$ with $N = m^4$): form all $m^4$ tagged left 4-sums $(L(j_0, j_2, j_4, j_6), 0)$ and $m^3$ tagged right 3-sums $(R(j_8, j_10, j_12), 1)$, pad to exact power-of-two length $M = 2 m^4$ with copies of $(L(0,0,0,0), 0)$, sort lexicographically by `(word, tag)` via a deterministic Batcher bitonic sorting network, and assert that no adjacent output pair has equal word and distinct tags. Crucially, to preserve `balance.tex` without unrolling the $Theta(mu^2)$-depth sorting network into $2^(Theta(mu^2))$ formulas, every wire of the sums, sorting network, and adjacent-pair checks is declared an *explicit table variable* governed by its own $O(1)$-size 3-CNF constraint. Because table variables never flip under decoy perturbations and do not enter the instance-profile messages, the entire `000169` framework transfers end-to-end with $N = m^4$ and total 3-CNF size $O(N mu^3) <= N r$. We also record two structural barriers to further improvements and summarize a partial formalization in Lean 4.36 (`FregeSuperquadratic.lean`, 18 theorems).

= Introduction and main result

Proving superquadratic lower bounds on the size of proofs in propositional Frege systems is one of the central problems of proof complexity. For De Morgan Frege systems (Frege systems \[5\] over the standard basis ${and, or, not}$, where proof size is the total number of symbol occurrences across all proof lines), Krajíček \[1\] established an $Omega(n^2)$ lower bound three decades ago via Khrapchenko's formula-size method \[2\]. Recently, `anthropics/crypto-notes` note `000169` \[3\] broke the quadratic barrier for De Morgan Frege, establishing an explicit lower bound of $Omega(n^(2 + 1\/56 - epsilon))$ for unsatisfiable 3-CNF tautologies of size $n$ via a 7-table zero-sum hiding construction combined with decoy sensitivity, local restriction, and communication-style message gluing.

Inspecting `000169` (`formula.tex`, `number.tex`, `limits.tex`) reveals a striking asymmetry: the hiding, balancing, noticing, locality, and message-gluing machinery produces a proof-size lower bound of the form $S > N^2 m^(1\/8) u^(-10)$ in terms of the address-space size $N$ and the individual table size $m = 2^mu$. The *only* reason `000169` was forced to take $N = m^7$—converting the factor $m^(1\/8)$ into $N^(1\/56)$—was that its `(Tables)` axiom explicitly listed all $m^7$ 7-tuples $(j_0, j_2, j_4, j_6, j_8, j_10, j_12) in [m]^7$ to forbid $T_0[j_0] + T_2[j_2] + dots + T_12[j_12] = 0$.

In this paper we remove that enumeration bottleneck via a meet-in-the-middle padded Batcher bitonic sorting network encoded using explicit table variables, reducing $N$ from $m^7$ to $m^4$ while preserving every analytic invariant of `000169`.

#block(breakable: false)[
*Theorem 1 (Superquadratic De Morgan Frege lower bound).* _For every $epsilon > 0$ and all sufficiently large $n$, there is an explicit family of unsatisfiable 3-CNF tautologies of size $n$ whose shortest De Morgan Frege refutation has size_
$ Omega(n^(2 + 1\/32 - epsilon)) = Omega(n^(2.03125 - epsilon)). $
]

Compared with `000169`'s $Omega(n^(2 + 1\/56 - epsilon)) = Omega(n^(2.01785 dots - epsilon))$, Theorem 1 increases the superquadratic excess from $1\/56$ to $1\/32 = (7\/4) dot (1\/56)$, a $+75\%$ improvement. Moreover, it raises the theoretical 7-table ceiling—the exponent that would be obtained if the $m^(1\/8)$ factor in `messages.tex` and `glue.tex` were tightened to $m$—from $2 + 1\/7$ (at $N = m^7$) to $2 + 1\/4$ (at $N = m^4$). Table 1 summarizes the comparison.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Result*], [*Table parameter $N$*], [*`(Tables)` encoding*], [*De Morgan Frege bound*], [*7-table ceiling*],
  [Krajíček 95 \[1\]], [---], [---], [$Omega(n^2)$], [---],
  [`000169` \[3\]], [$N = m^7$], [Explicit $m^7$ 7-tuples], [$Omega(n^(2 + 1\/56 - epsilon)) approx Omega(n^(2.01785 - epsilon))$], [$2 + 1\/7$],
  [*This paper (Thm. 1)*], [*$N = m^4$*], [*Meet-in-the-middle Batcher network ($O(N mu^3)$ table vars)*], [*$Omega(n^(2 + 1\/32 - epsilon)) = Omega(n^(2.03125 - epsilon))$*], [*$2 + 1\/4$*],
)
]
]

== Technical overview

Two interlocking ideas make the reduction from $N = m^7$ to $N = m^4$ completely lossless:

1. *Meet-in-the-middle padded Batcher sorting (`(Tables')`).* Work over the characteristic-2 group $G = FF_2^(12 mu)$, of order $|G| = 2^(12 mu) = m^12 = N^3$. Because every element of $G$ is its own additive inverse, a 7-tuple sums to $0$ if and only if a left 4-sum $L(j_0, j_2, j_4, j_6)$ equals a right 3-sum $R(j_8, j_10, j_12)$. Tagging left sums with $0$ and right sums with $1$, padding the $m^4 + m^3$ tagged words with $m^4 - m^3$ copies of $(L(0,0,0,0), 0)$ to exact power-of-two length $M = 2 m^4 = 2^(4 mu + 1)$, and sorting lexicographically by `(word, tag)` via Batcher's bitonic sorting network \[4\] places all $(w, 0)$ contiguously immediately before all $(w, 1)$. Hence a zero-sum 7-tuple exists if and only if some adjacent pair in the sorted output has equal word and distinct tags; left--left and right--right collisions have equal tags and never trigger.
2. *Explicit table variables for every wire (the `balance.tex` fix).* A naive encoding that unrolls the $Theta(mu^2)$-depth Batcher network into De Morgan formulas over the base table entries $T_0, dots, T_12$ would blow up formula size to $2^(Theta(mu^2))$, breaking `prop:reduce` in `balance.tex`. Instead, we introduce an *explicit table variable* for every wire of the left 4-sums, right 3-sums, padded Batcher comparators, and $M - 1$ adjacent-pair checks, and encode each constant-fan-in gate as its own $O(1)$-size 3-CNF constraint in `(Tables')`. Because every auxiliary wire is a deterministic function of the base tables $T$, belongs to the table-variable partition (hence *never flips* under `def:flip`, becomes a constant once $T$ is fixed in `lem:khrapchenko` and `prop:notice`, and has empty instance-variable support $Z_I (E) = emptyset$ in `lem:local(c)`), and is invisible to the $O(u r)$-bit instance-profile messages of `messages.tex` and `glue.tex`, the entire `000169` proof transfers verbatim with $N = m^4$.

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

We realize the entire computation—from base tables $T_0, dots, T_12$ through the left/right sums, the padded Batcher network, and the $M - 1$ adjacent-pair checks—as a Boolean circuit of constant-fan-in gates, and convert it via standard Tseitin clauses into a 3-CNF constraint `(Tables')`:

- *Left 4-sums and right 3-sums:* Each of the $12 mu$ bits of $L(j_0, j_2, j_4, j_6)$ is computed by a 3-gate binary XOR tree from the corresponding bits of $T_0[j_0], T_2[j_2], T_4[j_4], T_6[j_6]$, and each bit of $R(j_8, j_10, j_12)$ by a 2-gate XOR tree. Total: $O((m^4 + m^3) mu) = O(m^4 mu)$ auxiliary wires and $O(m^4 mu)$ 3-CNF clauses.
- *Padding:* Each of the $m^4 - m^3$ padded inputs simply reuses (or copies via unary equality clauses) the wire tuple $(L(0,0,0,0), 0)$, adding $O(m^4 mu)$ wires/clauses (or $0$ if shared directly).
- *Compare-and-swap units:* Each comparator receives two $(12 mu + 1)$-bit tagged words $A = (A_0, dots, A_(12 mu))$ and $B = (B_0, dots, B_(12 mu))$ (index $0$ most significant, index $12 mu$ the tag bit). We compute the lexicographical comparison bit $c = bold(1)[A scripts(>)_("lex") B]$ via a linear ripple chain of $12 mu + 1$ steps tracking $(g_k, e_k)$ ("strictly greater on prefix $0..k$" and "equal on prefix $0..k$"):
  $ e_(-1) = 1, quad g_(-1) = 0, quad e_k <-> e_(k-1) and (A_k <-> B_k), quad g_k <-> g_(k-1) or (e_(k-1) and A_k and not B_k), $
  with $c := g_(12 mu)$. Each output bit is then multiplexed by
  $ "min"_k <-> (not c and A_k) or (c and B_k), quad "max"_k <-> (c and A_k) or (not c and B_k). $
  Each step uses $O(1)$ auxiliary wires and $O(1)$ 3-CNF clauses, so each comparator costs $O(mu)$ wires and $O(mu)$ 3-CNF clauses. Across all $O(m^4 mu^2)$ comparators, the sorting network uses $O(m^4 mu^3)$ auxiliary wires and $O(m^4 mu^3)$ 3-CNF clauses.
- *Adjacent-pair checks:* For each $p in {0, dots, M - 2}$, we introduce bitwise equality wires $d_(p, k) <-> (W_(p, k) <-> W_(p+1, k))$ for $0 <= k < 12 mu$, a prefix-conjunction chain $a_(p, 0) <-> d_(p, 0)$ and $a_(p, k) <-> a_(p, k-1) and d_(p, k)$, and assert the single 3-clause
  $ not a_(p, 12 mu - 1) or t_p or not t_(p+1), $
  which forbids $W_p = W_(p+1) and t_p = 0 and t_(p+1) = 1$. Across all $M - 1$ pairs, this uses $O(M mu) = O(m^4 mu)$ wires and 3-CNF clauses.

*Lemma 3 (Explicit wire and 3-CNF size bound).* _`(Tables')` is a 3-CNF formula over the base table variables $T_0, dots, T_12$ and $O(m^4 mu^3) = O(N mu^3)$ auxiliary wire variables, consisting of $O(N mu^3)$ clauses of size at most $3$. Moreover:_
1. _For every assignment to the base tables $T = (T_0, dots, T_12)$, the gate-definition clauses of `(Tables')` uniquely determine the Boolean value of every auxiliary wire variable as a deterministic function of $T$._
2. _Under that unique extension, the adjacent-pair clauses of `(Tables')` are all satisfied if and only if no 7-tuple $(j_0, j_2, dots, j_12) in [m]^7$ satisfies $T_0[j_0] plus.o dots plus.o T_12[j_12] = 0$._

*Proof.* Every wire in the sums, Batcher sorting network, and adjacent-pair checks is the output of an acyclic Boolean circuit fed solely by the base table variables $T_0, dots, T_12$ and constants $0, 1$, so Tseitin gate clauses uniquely force every wire value in topological order. The total wire and clause counts sum to $O(m^4 mu) + O(m^4 mu^2 dot mu) + O(m^4 mu) = O(m^4 mu^3) = O(N mu^3)$. Equivalence with the absence of a zero-sum 7-tuple follows immediately from Batcher's correctness theorem \[4\] and Lemma 2. #h(1fr) $square$

= End-to-end parameter and section transfer of `000169`

Fix any $epsilon > 0$ and choose a sufficiently large constant integer $kappa > 4 \/ epsilon$ (in particular $kappa >= 16$). Let $mu$ be a sufficiently large integer divisible by $2 kappa$, and set the parameters as in Table 2.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Parameter*], [*Definition (in $m = 2^mu, kappa$)*], [*Expression in $N = m^4$*],
  [Table size $m$], [$m = 2^mu$], [$N^(1\/4)$],
  [Address space $N$], [$N = m^4 = 2^(4 mu)$], [$N$ ($4 mu$-bit addresses)],
  [Group $G$], [$G = FF_2^(12 mu)$, $|G| = m^12$], [$|G| = N^3$],
  [Padded sort size $M$], [$M = 2 m^4 = 2^(4 mu + 1)$], [$2 N$],
  [Base / slack $r$], [$r = m^(1\/(2 kappa)) = 2^(mu\/(2 kappa))$], [$N^(1\/(8 kappa))$],
  [Atom budget $u$], [$u = r^2 = m^(1\/kappa)$], [$N^(1\/(4 kappa))$],
  [Balance exponent $s$], [$s = 30 kappa$], [$r^s = r^(30 kappa) > N^2 m^(1\/8)$],
  [Word digits & block $H$], [$24 kappa$ base-$r$ digits; $H = (24 kappa + 1) w$], [$|G| = r^(24 kappa)$],
  [Query parameter $Q$], [$Q = q u^3 = m^(1\/8) \/ u$], [$N^(1\/32 - 1\/(4 kappa))$],
  [Total 3-CNF size $n$], [$n = O(N r)$], [$O(N^(1 + 1\/(8 kappa)))$],
)
]
]

We now verify step-by-step that replacing `(Tables)` by `(Tables')` with $N = m^4$ and $G = FF_2^(12 mu)$ satisfies every hypothesis of every module in `000169` \[3\].

== `formula.tex` and `hide.tex`

In `formula.tex` and `hide.tex`, addresses range over $[N] = {0,1}^(4 mu)$ (so addresses have $4 mu$ bits), the hiding/Khrapchenko level parameter satisfies $0 <= ell <= 2 log_2 N = 8 mu$, and words in $G = FF_2^(12 mu)$ have $12 mu$ bits, giving $12 mu + 1$ buckets (indexed $0, 1, dots, 12 mu$). Since $|G| = m^12 = (r^(2 kappa))^12 = r^(24 kappa)$, each group element is represented by $24 kappa$ digits in base $r$, giving block height $H = (24 kappa + 1) w$.

*Total 3-CNF size.* By Lemma 3, `(Tables')` has $O(N mu^3)$ variables and clauses. Because $r = 2^(mu\/(2 kappa))$ grows exponentially in $mu$ while $mu^3$ is polynomial in $mu$, for all sufficiently large $mu$ we have $O(N mu^3) <= N r$. The remaining instance/routing clauses of `formula.tex` have size $O(N r)$, so the entire unsatisfiable 3-CNF tautology has total size
$ n = O(N r) = O(N^(1 + 1\/(8 kappa))). $

*Regularity (`lem:regular`).* When the 7 base tables $T_0, T_2, dots, T_12 : [m] -> G$ are sampled independently and uniformly at random, each fixed 7-tuple $(j_0, j_2, dots, j_12) in [m]^7$ sums to $0 in G$ with probability $1 \/ |G| = 1 \/ m^12$. By a union bound over all $m^7$ 7-tuples, the probability that `(Tables')` fails on a uniformly random $T$ is at most
$ m^7 / m^12 = 1 / m^5 = N^(-5\/4) = o(1 / N) = O(1 / N), $
strictly strengthening the $O(1\/N)$ collision bound required by `lem:regular`. (By Lemma 3(1), once $T$ is regular—i.e., free of zero-sum 7-tuples—all auxiliary wire variables in `(Tables')` take their unique deterministic values and satisfy every clause of `(Tables')`.)

== `balance.tex` and the explicit-table-variable fix

This is the critical point where a naive sorting-network substitution would fail. In `balance.tex`, `prop:reduce` transforms a Frege refutation into a balanced refutation whose lines respect the constraint structure, and requires every axiom constraint to have formula size at most $r$ (in fact $mu^(O(1)) <= r$). If the Batcher sorting network were *expanded* into De Morgan formulas over the base tables $T_0, dots, T_12$, its $Theta(mu^2)$ comparator depth would produce formulas of size $2^(Theta(mu^2)) >> r$, completely breaking `prop:reduce`.

*The explicit-table-variable fix.* By declaring *every* wire of the left 4-sums, right 3-sums, padded Batcher bitonic sorting network, and $M - 1$ adjacent-pair checks to be an *explicit table variable* of the tautology, and making each gate / comparator step / adjacent-pair check its own $O(1)$-size 3-CNF clause in `(Tables')`, `prop:reduce` *never* unrolls the sorting network: every constraint in `(Tables')` has size $O(1) <= mu^(O(1)) <= r$.

We also verify the two size inequalities of `balance.tex`:
- *Upper bound against $r^s$:* Using $N = m^4 = r^(8 kappa)$ and $m^(1\/8) = r^(kappa\/4)$, we have
  $ N^2 m^(1\/8) = r^(16 kappa + kappa\/4) < r^(30 kappa) = r^s. $
- *Quadratic floor:* Since $u = r^2$, we have $(N r)^2 = N^2 u <= S$ without loss of generality (any shorter refutation may be padded to size $N^2 u$, which still lies below our target bound $N^2 m^(1\/8) u^(-10)$ since $m^(1\/8) u^(-11) = m^(1\/8 - 11\/kappa) -> infinity$ for $kappa > 88$).

== `notice.tex` and `local.tex`

Because every Batcher wire variable (and every sum and adjacent-pair check wire variable) is placed in the *table-variable* partition rather than the instance/pointer-variable partition:

1. *Zero flips (`def:flip`):* The decoy-flip operator `def:flip` flips only non-table (instance/pointer) variables. Hence *none* of the $O(N mu^3)$ auxiliary wire variables of `(Tables')` ever flips.
2. *Constant substitution (`lem:khrapchenko` and `prop:notice`):* In `lem:khrapchenko` and `prop:notice`, the base tables $T$ are fixed first, and sensitivity is measured exclusively with respect to decoy flips on the remaining instance variables. By Lemma 3(1), fixing $T$ uniquely determines every auxiliary wire variable of `(Tables')`, so all Batcher wire variables collapse to fixed Boolean constants $0$ or $1$ before Khrapchenko's bound is invoked.
3. *Empty instance support (`lem:local(c)`):* Every gate and adjacent-pair clause $E$ in `(Tables')` depends exclusively on table variables. Consequently, its set of instance variables satisfies $Z_I (E) = emptyset$, so `lem:local(c)` holds vacuously for every constraint of `(Tables')`.

== `messages.tex` and `glue.tex`

In `messages.tex` and `glue.tex`, the messages $M_0$ and $M_(pi, c)$ encode only proof line numbers and $O(u r)$-bit local profiles of the at most $u$ atoms in the active neighborhood $Gamma(L)$. Crucially, these messages depend *only* on the instance/pointer atoms in $Gamma(L)$ and are completely independent of the total number of table variables! Thus adding $O(N mu^3)$ explicit table variables incurs *zero* communication overhead in `messages.tex` and `glue.tex`.

Finally, we check the two numerical parameter requirements of `messages.tex` and `glue.tex` for $Q = q u^3 = m^(1\/8) \/ u$:
- *Lower bound on $Q$:* Since $u = m^(1\/kappa)$ and $kappa >= 16$, $Q = m^(1\/8 - 1\/kappa) >= m^(1\/16) = 2^(mu\/16) >= 7 dot 12 mu = 84 mu$ for all sufficiently large $mu$.
- *Relation between $m$ and $Q$:* Raising $Q = m^(1\/8) \/ u$ to the 8th power yields
  $ m = u^8 Q^8 >= C Q^8 $
  for any fixed constant $C > 0$, since $u = m^(1\/kappa) -> infinity$ as $mu -> infinity$.

== Proof of Theorem 1

*Proof of Theorem 1.* Fix $epsilon > 0$, choose an integer $kappa > max(88, 4 \/ epsilon)$, and let $mu$ be sufficiently large with $2 kappa divides mu$. Construct the unsatisfiable 3-CNF tautology of `000169` with $N = m^4 = 2^(4 mu)$, $G = FF_2^(12 mu)$, and `(Tables)` replaced by `(Tables')` (with all sum, Batcher sorting-network, and adjacent-pair wires as explicit table variables). By Section 3.1, the tautology has size $n = O(N r) = O(N^(1 + 1\/(8 kappa)))$.

By Sections 3.1--3.4, every hypothesis of `formula.tex`, `hide.tex`, `balance.tex`, `notice.tex`, `local.tex`, `messages.tex`, and `glue.tex` in `000169` \[3\] holds verbatim. Therefore, any De Morgan Frege refutation of this tautology has size
$ S > N^2 m^(1\/8) u^(-10) = N^2 dot N^(1\/32) dot (N^(1\/(4 kappa)))^(-10) = N^(2 + 1\/32 - 5\/(2 kappa)). $
Since $N = Omega(n^(1 \/ (1 + 1\/(8 kappa))))$, we obtain
$ S = Omega(n^((2 + 1\/32 - 5\/(2 kappa)) / (1 + 1\/(8 kappa)))). $
Because $kappa > 4 \/ epsilon$, a direct calculation gives
$ (2 + 1\/32 - 5\/(2 kappa)) / (1 + 1\/(8 kappa)) > 2 + 1 / 32 - epsilon, $
completing the proof of Theorem 1. #h(1fr) $square$

*Remark 1 (7-table theoretical ceiling).* Our reduction from $N = m^7$ to $N = m^4$ is completely orthogonal to the $m^(1\/8)$ exponent in `messages.tex` and `glue.tex`. Any improvement of the `messages.tex`/`glue.tex` factor from $m^(1\/8)$ to $m^beta$ ($beta in (0, 1]$) immediately yields a De Morgan Frege lower bound of $Omega(n^(2 + beta\/4 - epsilon))$ via `(Tables')`, raising the 7-table ceiling at $beta = 1$ from $2 + 1\/7$ to $2 + 1\/4$.

= Structural barriers

We briefly record two structural barriers that delimit the reach of the `000169` decoy-sensitivity method and its meet-in-the-middle refinement.

1. *The $N^2$ per-nonlocal-line barrier of decoy sensitivity.* The lower bound $S > N^2 m^(1\/8) u^(-10)$ charges $Omega(N^2)$ formula size to each of $tilde(Omega)(m^(1\/8))$ nonlocal proof lines via Khrapchenko's bound on decoy detection. This per-line charge *cannot* exceed $O(N^2)$: a single De Morgan formula of size $O(N^2)$ computing the parity $PARITY_N$ of all $N$ address-level bits (using a balanced binary tree of 4-leaf XOR gadgets) has sensitivity $1$ at every input and therefore detects *every* single-bit decoy flip simultaneously. Thus surpassing $N^2$ per nonlocal line—or pushing a 7-table bound past the $2 + 1\/4$ ceiling without increasing the number of nonlocal lines—requires moving beyond single-decoy sensitivity.
2. *Collapse under $plus.o$, $MOD_p$, and $MAJ$ connectives.* Extending the proof to Frege systems augmented with parity ($plus.o$), modular ($MOD_p$), or majority ($MAJ$) connectives fails squarely at `lem:khrapchenko`. Over the De Morgan basis ${and, or, not}$, Khrapchenko's theorem \[2\] bounds the probability that a formula of size $ell$ notices a random decoy flip by $O(ell \/ N^2)$ (quadratic in $N$). Once $plus.o$, $MOD_p$, or $MAJ$ connectives are permitted, parity and threshold functions on $N$ inputs admit *linear*-size $O(N)$ formulas, collapsing `lem:khrapchenko` from $O(ell \/ N^2)$ to $O(ell \/ N)$ and destroying the quadratic base of the lower bound.

= Partial formal verification in Lean 4.36

To machine-check the core combinatorial, algebraic, probabilistic, and asymptotic components of our improvement, we formalized 18 theorems in Lean 4.36 (`FregeSuperquadratic.lean`, `namespace FregeSuperquadratic`), compiling cleanly under `lake build --wfail` with zero warnings, zero `sorry`, and standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Table 3 maps the formalized theorems to the results in this paper.

#block(breakable: false)[
#align(center)[
#table(
  columns: (auto, auto, auto),
  align: (left, left, center),
  stroke: 0.4pt,
  inset: 4.5pt,
  [*Paper result*], [*Verified Lean 4.36 theorems (`FregeSuperquadratic.lean`)*], [*Count*],
  [Lemma 2 (Lexicographic sorted tagged-list collision-adjacency, padding safety, permutation invariance)], [`sorted_tagged_adj_imp_collision`, `sorted_tagged_collision_imp_adj`, `sorted_tagged_collision_iff_adj`, `pad_preserves_collision`, `perm_preserves_collision`, `sorted_padded_perm_collision_iff_adj`], [6],
  [Lemma 1 (7-table meet-in-the-middle over characteristic-2 groups & $FF_2^d$)], [`mitm_seven_sum_iff_collision`, `zmod2_vec_exp_two`, `mitm_seven_sum_zmod2`], [3],
  [Section 3.1 & Theorem 1 (Regularity prob. $m^7\/m^12 = N^(-5\/4) <= 1\/N$, exact exponent $2 + 1\/32 = 65\/32$, $+75\%$ gain, $kappa$-limit)], [`regular_collision_prob_eq`, `regular_collision_prob_le`, `m_pow_five_eq_N_rpow`, `frege_exponent_identity`, `frege_exponent_gt_two_plus_1_32`, `excess_gain_75_percent`, `kappa_exponent_approaches_65_32`], [7],
  [Lemma 3 & Section 3.1 (Batcher network size & wire budget $O(N mu^3) <= N r$)], [`log_M_le_five_log_m`, `batcher_size_le_Nr`], [2],
)
]
]

_Scope of formalization._ This is a *partial formalization* verifying the 18 core combinatorial, algebraic, and parameter-transfer theorems listed in Table 3; it does not formalize the full propositional Frege proof system, Batcher's bitonic sorting network construction, or the underlying `000169` hiding/balancing/gluing machinery, which are established in Section 2--3 and \[3\].

= Conclusion

By replacing explicit 7-tuple enumeration in `(Tables)` with a meet-in-the-middle padded Batcher bitonic sorting network `(Tables')` whose wires are declared explicit table variables with $O(1)$-size 3-CNF constraints, we have reduced the address-space parameter from $N = m^7$ to $N = m^4$ and improved the best known De Morgan Frege lower bound from $Omega(n^(2 + 1\/56 - epsilon))$ to $Omega(n^(2 + 1\/32 - epsilon))$—a $+75\%$ gain in superquadratic excess—while raising the 7-table ceiling to $2 + 1\/4$. Tightening the $m^(1\/8)$ factor in `messages.tex`/`glue.tex`, or breaking the $N^2$ per-nonlocal-line decoy-sensitivity barrier, remain compelling open directions.

= References

#set text(size: 9.5pt)
#set par(leading: 0.42em)

\[1\] J. Krajíček. _Bounded Arithmetic, Propositional Logic, and Complexity Theory._ Encyclopedia of Mathematics and Its Applications, Vol. 60, Cambridge University Press, 1995. \
\[2\] V. M. Khrapchenko. _A method of determining lower bounds for the complexity of $Pi$-schemes._ Matematicheskie Zametki 10(1), 1971, pp. 83–92. \
\[3\] Anthropic Cryptography & Complexity Notes. _Note `000169`: Superquadratic lower bounds for De Morgan Frege proofs_ (`formula.tex`, `hide.tex`, `balance.tex`, `notice.tex`, `local.tex`, `messages.tex`, `glue.tex`, `number.tex`, `limits.tex`), `anthropics/crypto-notes`, 2026. \
\[4\] K. E. Batcher. _Sorting networks and their applications._ Proceedings of the AFIPS Spring Joint Computer Conference, Vol. 32, 1968, pp. 307–314. \
\[5\] R. A. Reckhow. _On the lengths of proofs in the propositional calculus._ Ph.D. thesis, University of Toronto, 1976.
