#set document(title: "One wire can make Resolution proofs exponentially longer", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 19pt, weight: "bold")[One wire can make Resolution proofs \ exponentially longer]

Daniel Berlin#footnote[The separation for every positive integer parameter is formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/wire-criticality")[github.com/dberlin/random-agent-research/tree/main/wire-criticality].] \
19 December 2026]

*Abstract.* Redirecting one input of a NOT gate can change the shortest Resolution refutation from linear to exponential without changing the Boolean function of any wire. Both encodings are minimally unsatisfiable: deleting any one clause, even a single gate clause, makes the formula satisfiable. Before the final assertion, both admit the same unique assignment. We prove a transfer theorem: any minimally unsatisfiable CNF can be recovered by restriction after the edit, while the original encoding has a linear refutation. The circuit uses two layers of unbounded fan-in gates followed by the inverter. The external constraints are common to both encodings.

= The separation

There are two ways to show that a wire carries a particular bit. One can trace a connection, or one can prove an identity. The two methods can have very different costs. In the example below the identity holds on _all_ inputs, not merely on the input allowed by the constraints. Neither encoding contains a clause that can be dropped while preserving the contradiction.

Let $H$ be a minimally unsatisfiable CNF with clauses $C_i$ indexed by $i in I$ on data variables $x_j$, $j in X$. Minimality means that deleting any one clause restores satisfiability. Write
$ L = 1 + |X| + sum_(i in I) (1+|C_i|). $
Count literal occurrences for formula size and binary cuts in a Resolution DAG for proof length $R$, with free axioms and weakening.

*Transfer theorem.* There are two circuits with the same primary inputs and the same gate types, differing only in the source of the last inverter. Their complete gate definitions, common constraints and common assertion give CNFs $G_0,G_1$ with these properties:

- Every corresponding wire computes the same function. Without the assertion both encodings have the same unique model on their declared variables.
- Each $G_h$ is minimally unsatisfiable and has at most $66 L$ literal occurrences.
- $R(G_0) <= 11 L$ and $R(G_1) >= R(H)$.

*Exponential separation.* For every integer $k >= 1$ there is such a pair of size $O(k)$ with a refutation using $O(k)$ cuts before the edit, but requiring at least $2^k$ cuts afterwards. We construct a linear-size hard input in Section 5. Pass to any inclusion-minimal unsatisfiable subset. Its refutation length cannot decrease: every refutation using the subset is also one using the original axioms. Apply the transfer theorem. This use of a minimal subset is existential and does not require an efficient minimization algorithm.

= The circuit and its one edit

Add a primary bit $a$. Use the data literals in $C_i$ as signed inputs and form
$ q_i = a or C_i, quad b = ⋀_(i in I) q_i, quad w = cases(not a & "before", not b & "after"). $
When $a=1$, all rows are true. When $a=0$, at least one row is false since $H$ is contradictory. Thus $b=a$ identically. In particular both versions of $w$ compute $not a$. This proves equality of the entire vector of wire functions without using any external constraint.

For an OR gate on a set $U$ of literals with output literal $o$, use its complete definition
$ (not o or ⋁_(l in U) l), quad (o or not l) quad (l in U). $
For the AND use the same convention with $o=not b$ and inputs $not q_i$. Denote by $D$ the clauses of these two layers. For the inverter with source $p$ use $p or w$ and $not p or not w$. These two binary clauses are the only ones edited.

= Making every clause indispensable

The obvious test $w=a$ would leave the whole computation of $b$ redundant in the original circuit. To prevent this we allow the external constraints to inspect the internal wires. For each clause $K in D$ introduce a selector $s_K$ and add the tests
$ not s_K or not l quad (l in K). $
A selected clause must be false. Add a bit $t$ with the single constraint $not t or ⋁_(K in D) s_K$. In any honest circuit assignment all selectors and $t$ vanish. In a deletion witness $t=1$ can instead disable the comparison.

Write $B = t or not a or w$. The remaining common constraints and the final assertion are
$ F &= t or a or not w, \
 P_j &= B or not x_j quad (j in X), \
 A &= B or ⋁_(j in X) x_j quad "(assertion)". $
With the circuit intact, $F$ forces $a=1$ since $w=not a$. Then $B$ is false, so all pins $P_j$ force zero data. This fixes every declared bit and gives a model until $A$ is added. The assertion excludes precisely this remaining model.

*Gate rows.* Consider one OR definition with all other definitions imposed. Suppose its inputs can be all false, or have just one prescribed true literal, with the output bit freely set in either case. For each defining clause $K$ we can then falsify $K$ alone, or make any prescribed literal of $K$ its sole true literal while satisfying the whole definition:

- For the long clause, put all inputs false and the output true to falsify it. To satisfy it uniquely at $not o$, change the output to false; to satisfy it uniquely at an input, turn on just that input and keep the output true.
- For $o or not l$, turn on just $l$ and set the output false to falsify it. With just $l$ on and the output true, only $o$ satisfies this clause. With all inputs and the output false, only $not l$ does.

For a lower gate, $C_i$ admits a falsifying assignment by minimality. Flipping one data variable realizes any specified singleton literal, since the clause contains no complementary pair. The fresh bit $a$ gives the remaining singleton. Set the other rows honestly and recompute $b$. For the top gate, $a=1$ realizes no failures. To realize just the failure at $i$, take $a=0$ and any model of $H$ with $C_i$ deleted. This is where minimality of the input matters.

*Deletion witnesses.* If $K in D$ is deleted, set only $s_K$ among the selectors, set $t=1$, and use the row falsifying only $K$. If a test for $l in K$ is deleted, use the same controls and the row satisfying $K$ only at $l$. In either case compute the inverter on its actual source. Deleting the constraint on $t$ permits $t=1$ with no selector and honest gates.

For every remaining deletion, set all selectors and $t$ to zero and compute the first two layers honestly. The following assignments work on both sides; unmentioned data bits are zero.

#align(center)[#table(columns: (auto,auto,auto,auto), inset: (x: 8pt,y: 3pt), stroke: none,
  table.hline(), [Deleted clause], [$a$], [$w$], [Data set to one], table.hline(),
  [$p or w$], [0], [0], [none],
  [$not p or not w$], [1], [1], [none],
  [$F$], [0], [1], [none],
  [$P_j$], [1], [0], [$x_j$],
  [$A$], [1], [0], [none], table.hline())]

= Proof length

*Before.* Resolve each $K$ against its tests to obtain $not s_K$, at a cost of $|K|$ cuts. Strip the selectors from the constraint on $t$ to obtain $not t$. Resolve $A$ with the pins to obtain $B$. With the old inverter, $F$ and $B$ yield $t or a$ and $t or not a$ in one cut each. Two more cuts finish. If $W$ is the literal count of $D$, this costs at most $M = W+|D|+|X|+5$. An OR definition on $r$ literals contributes at most $4r+2$ to $W+|D|$. Summing over the two layers gives $M <= 11 L$. Counting the binary tests, the selector constraint, the two inverter clauses, the pins, $F$ and $A$ gives size at most $6M$.

*After.* Set $a=w=t=0$, all selectors to zero and $b=q_i=1$ for every row. This assignment respects the new inverter. The surviving clauses are exactly $C_i$. Restricting a proof preserves a cut on a free pivot and needs at most weakening on a fixed pivot, so the restricted proof costs no more. This proves the theorem.

= A linear-size source of exponential length

Here is a self-contained source lower bound. We use the small-support argument behind width lower bounds \[1\], but count restrictions directly on the conclusions of binary cuts.

*Incidence.* Fix $k >= 1$ and put $n=65536 k$. There are $2n$ rows with six labeled slots in each. Assign a variable from $[n]$ to each slot so that any $s$ rows, $1 <= s <= 4 k$, touch more than $4s$ variables. To see this, fill the slots independently and uniformly, allowing repetition. For a fixed $s$, the probability of failure is at most
$ binom(2n,s) binom(n,4s) (4s/n)^(6s)
  <= (7776 s/n)^s <= 2^(-s). $
Indeed $binom(m,j) <= (3m/j)^j$, by the exponential series and $e<3$. The finite sum of the bounds is less than one. In a collection touching $u>4s$ variables, more than $2s$ occur just once: if $v$ occur once then $6s>=2u-v$.

*Equations and clauses.* A row demands that the parity of its six slots equal a prescribed bit. Choose a right-hand side not attained by any assignment; there are $2^(2n)$ choices but at most $2^n$ attainable vectors. Represent each variable by the exclusive or of a pair of fresh data bits. For each row, forbid each assignment to its twelve positions having the wrong parity, using one clause per forbidden pattern. Repeated slots cause no problem: a pattern that assigns conflicting values to one bit gives a tautological clause. There are at most $2n dot 4^6$ clauses of width at most twelve on $2n$ bits. Thus $L <= 106499 n$ even before minimization.

*Choosing a restriction.* Suppose there is a refutation using fewer than $2^k$ cuts. Independently in each pair choose a uniform side and a uniform value to fix there. This leaves every assignment to the logical variables possible: the other bit is determined by the intended parity. A clause touching more than $4k$ pairs escapes being made true with probability at most $(3/4)^(4k) <= 2^(-k)$, since one chosen literal per pair suffices. There is therefore a choice making every such cut conclusion true. We need not count weakened copies or axioms.

*Shrinking supports.* For this fixed choice, a set of rows supports a clause if all logical assignments satisfying those rows make the clause true in the associated data assignment. Other variables may be fixed to zero. If at most $4k$ rows support a clause touching at most $4k$ pairs, reduce that support to at most $2k$ rows as follows. While its size $s$ exceeds $2k$, more than $2s$ logical variables occur just once. Choose one whose pair is absent from the clause. Delete its row. Any assignment satisfying the remaining rows can be repaired on that one variable to satisfy the deleted row, without affecting the clause. The smaller set therefore still supports it.

Each axiom has a one-row support. Weakening preserves supports. A cut has the union of its parents’ supports, of size at most $4k$ by induction. A wide conclusion is already true, and a narrow one admits the reduction above. Thus the empty clause has a support of size at most $2k$. Since it touches no pairs, the same deletion argument continues all the way to zero. No rows can force a contradiction on every assignment. This proves the lower bound.

= Scope and prior work

Opposite parity encodings already give exponential Resolution lower bounds \[2\], and circuit equivalence checking routinely exploits proofs that corresponding gates agree \[3\]. The one-wire gap alone follows by redirecting an inverter between equivalent parity outputs. That argument leaves the unused computation dispensable in the easy encoding. Here the selectors make every individual clause necessary, while the hard restriction still exposes the input contradiction. The external constraints inspect internal signals; this is not a claim about a bare output-only miter.

`Wire.Base.headline` in `Headline.lean` proves the separation for every positive integer $k$, including existence of a refutation after the edit. `Expansion.lean` and `Bottleneck.lean` supply the counting and support arguments. `Wire.lean` proves the transfer and minimization steps; `Gates.lean` and `Instrument.lean` verify the circuit, unique model and deletion witnesses. The proof uses the counted DAG calculus of `minimal-neighbors`.

= References
#let refitem(i, authors, title, url) = block(above: 0.5em, below: 0.5em)[\[#i\] #authors #link(url)[#emph(title)] ]
#refitem(1, "E. Ben-Sasson and A. Wigderson.", "Short proofs are narrow—Resolution made simple. JACM, 2001.", "https://doi.org/10.1145/375827.375835")
#refitem(2, "L. Chew, A. de Colnet, F. Slivovsky and S. Szeider.", "Hardness of Random Reordered Encodings of Parity for Resolution and CDCL. AAAI, 2024.", "https://arxiv.org/abs/2402.00542")
#refitem(3, "S. Chatterjee, A. Mishchenko, A. Kuehlmann and R. Brayton.", "On Resolution Proofs for Combinational Equivalence. DAC, 2007.", "https://people.eecs.berkeley.edu/~alanmi/publications/2007/dac07_res.pdf")
