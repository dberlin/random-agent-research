#set document(title: "XOR range avoidance requires Ω(√N) bits for the winning key and its private transcript", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#align(center)[#text(size: 19pt, weight: "bold")[XOR range avoidance requires $Omega(sqrt(N))$ bits \ for the winning key and its private transcript]

Daniel Berlin#footnote[Lemma 2 and Theorem 3 are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/rectangle-orders")[github.com/dberlin/random-agent-research/tree/main/rectangle-orders].] \
17 December 2026]

*Abstract.* Suppose $k>=2$ parties hold XOR shares of a table of $N$ words. Each of at most $2^m$ keys runs its own deterministic communication protocol before learning the identity of its rival. A comparison sees only the keys and their transcripts. If the winning record always identifies a word missing from the table and every winning run uses at most $t$ bits, then $2N<=(m+t)(m+t+1)$. The proof finds a rectangle with a constant winner among $2^h$ possible winning records. Applied to the two-party comparison tree, the AND-protocol bound of Impagliazzo and Williams [5] gives a loss of $O(h^2)$ bits. We retain at least a $2^(-h(h+1)/2)$ fraction of each party's inputs for every $k$, using only asymmetry and the existence of a key beating all others.

= Introduction

Two parties hold tables $x,y$ of $N$ rows each, with entries in $W = {0,1}^b$. The table to be avoided has rows $x_i ⊕ y_i$, where $⊕$ denotes bitwise XOR. All pairs of tables are allowed. A correct output is a word different from every row. The usual parameters are $N=2^n$ and $b=n+1$, so an answer always exists. More generally $k>=2$ parties can each hold a table and the rows are the XORs of all $k$ shares.

A nonempty finite key set is fixed in advance. Each key specifies its own deterministic binary protocol tree. At a node the designated speaker sends one bit computed from that party's entire input and the path so far. The tree, including the choice of speaker and when to stop, is public. Local computation is unrestricted. The runs are separate: no key learns its opponent's identity, transcript or intermediate state during its own run. A *record* is a key together with its terminal bit string.

A fixed rule compares two records with no further access to the input. On each input these comparisons give a strict linear order on the keys. Only the least key's record is used to decode the output. In particular any input-dependent information used in decoding must be in that record. The bit budget applies to the least key on each input, not to the sum of the lengths, nor to that key on inputs where it loses.

*Theorem 1.* Let $m,t$ be nonnegative integers. With at most $2^m$ keys and at most $t$ bits on each winning run, correct avoidance requires
$ 2 N <= (m+t)(m+t+1). $
This holds for every $k>=2$. In particular, for $N=2^n$ the sum of the two budgets is at least $(sqrt(1+8 dot 2^n)-1)/2$. The conclusion still holds if the comparison is merely asymmetric and on every input there is a key beating all others.

The separate-access condition matters. In the reduction of Korten and Pitassi [1, Lemmas 11–12], a comparison can use the identities of both keys to determine what to inspect. Here each key must supply the same transcript against every rival on a given input. This gives one rectangle per record, independent of the opposing key.

= From protocols to rectangles

Let $D = D_1 times dots.c times D_k$ be a product of nonempty finite input sets. For a record $v$, write $R_v$ for the inputs on which its key follows that path, *whether or not it wins*. This is a rectangle: the transcript fixes each speaker's local tests and their required answers. Each party can take its coordinate from any input realizing that transcript. On the resulting tuple the bits replay in order. This familiar argument [2] also works for a fixed pair of rivals, but then gives no single activation set for a key across all rivals.

Take the records that win somewhere. There are at most $T=2^(m+t)$ of them: for any one key, the paths to leaves at depths at most $t$ are prefix-free, so there are at most $2^t$ such paths. This count remains valid if other paths go much deeper. One can instead include all short leaves, even unreachable ones. The rectangles cover the domain. They need not partition it, and a record need not be the winner throughout its own rectangle.

Write $w(z)$ for the winning record at input $z$. Use a relation $v arrow.r u$ to mean that $u$ is allowed to win while $v$ is active. Include the diagonal, and for distinct coactive records put $v arrow.r u$ when $u$ beats $v$. Distinct records of the same key cannot be coactive. Leave other distinct pairs unrelated. We use just
$ z in R_(w(z)), quad z in R_v ⇒ (v → w(z)), quad
   ((v → u) ∧ (u → v)) ⇒ v=u. $
Thus the results below apply directly to an abstract rectangle cover with such a relation and winner map. We may work inside any smaller nonempty product domain and retain any set of candidates containing all its winners. Extra candidates cannot invalidate the argument.

== Eliminating records

*Lemma 2 (one phase).* Given $s>=1$ candidates, there is a subrectangle with at most $ceil(s/2)$ remaining candidates and at least $1/s$ of each original side. Its candidate set contains every winner on the subrectangle.

*Proof.* For $s=1$ do nothing. Otherwise count allowed pairs in the current candidate set. The diagonal contributes $s$ and each unordered distinct pair contributes at most one. Hence some $v$ allows at most $(s+1)/2$ candidates; fix this pivot. Intersect its activation rectangle with the current domain.

If every intersected side has at least $1/s$ of its current size, restrict to that intersection. Keep just the candidates allowed by $v$. This is safe even if $v$ itself never wins on the intersection, and the new count is at most $ceil(s/2)$.

Otherwise, on one side with fraction below $1/s$, delete the intersected part of that side. Leave all other sides alone. Now $v$ cannot be active, so discard it. The shortened side retains more than $(s-1)/s$ of its size. Apply the lemma inductively with $s-1$ candidates. Each side retains at least $((s-1)/s) dot 1/(s-1) = 1/s$ of its original size, and $ceil((s-1)/2) <= ceil(s/2)$. This proves the lemma.

*Theorem 3 (stabilization).* If at most $2^h$ records suffice to cover all winners, there is a subrectangle with one constant winning record and with each side retaining a fraction at least
$ ∏_(j=1)^h 2^(-j) = 2^(-h(h+1)/2). $

Indeed after one phase for $h>=1$ the count is at most $2^(h-1)$ and each side keeps at least a $2^(-h)$ fraction. Repeat until $h=0$. A single candidate then accounts for all winners. The proof also works with independent probability measures on the sides, using their masses in place of sizes.

= The XOR obstruction

*Lemma 4.* A rectangle of inputs on which one fixed word is absent from all $N$ XOR rows has relative volume at most $2^(-k N)$.

#block(breakable: false)[*Proof.* Suppose the sides $B_1,...,B_k$ are nonempty. Let $P_(j,i)$ be the set of words appearing at row $i$ in some share in $B_j$, and let $a_(j,i) = abs(P_(j,i))/abs(W)$. Fix a row and two parties $j,l$. Choose any shares on all other sides. After XORing their row entries into the forbidden word we obtain a target $z$ for these two parties. The sets
$ {u ⊕ z : u in P_(j,i)} quad "and" quad P_(l,i) $
are disjoint. Otherwise we could choose those two shares independently and realize the forbidden word in this row. Translation preserves cardinality, so $a_(j,i)+a_(l,i)<=1$, whence $a_(j,i) a_(l,i) <= 1/4$. Multiplying over unordered pairs, every party occurs $k-1$ times. Thus $product_j a_(j,i) <= 2^(-k)$.]

Each share is determined by its row entries. In particular, $abs(B_j) <= product_i abs(P_(j,i))$ even if the entries are very strongly correlated within that side. Multiplying the normalized bounds over parties and then over rows proves the lemma.

*Proof of Theorem 1.* Apply Theorem 3 with $h=m+t$. The output is fixed on its rectangle because the winning record is fixed. Correctness and Lemma 4 give
$ 2^(-k h(h+1)/2) <= 2^(-k N), $
as desired. Alternatively, fix all but two shares to zero and apply the two-party case. The fixed parties' bits can be computed from the public path and need not be sent.

For two parties the volume bound is exact for $b>=1$: prescribe the first bit of each share in each row so their XOR differs from the first bit of the forbidden word, leaving the other bits arbitrary. For one key the transcript rectangles partition the domain, so volume alone gives the stronger $t>=k N$.

A key bound is necessary. When $abs(W)>N$, give every tuple of shares its own key. Each party sends one bit reporting whether its share matches the guess. Rank fully matching records first and break ties by any fixed order of keys. The unique matching key determines the table and hence an absent word; it uses $k$ bits. The cost has moved into the key set.

= Relation to rectangle decision lists

A rectangle overlay [3], or rectangle decision list [4, Section 1.3], uses the first satisfied entry of one globally ordered list. Our comparisons need not give such an order on the original rectangles. For example, let one coordinate range over three symbols, and let three rectangles each omit a different symbol on this side only. Orient them cyclically. Each input activates exactly two, so their winner is well defined, but no order of these three entries with their own record labels reproduces all three choices. This can be implemented by one bit per key reporting activity, with active keys before inactive ones.

There is nevertheless a conversion. Test membership in the pivot rectangle from Lemma 2. On a yes retain the allowed candidates; on a no delete the pivot. Repeat until one remains. This is a tree of rectangle tests of depth at most $s-1$, with at most $ceil(log_2 s)$ yes answers on a path. In the two-party setting it is an AND-protocol in the sense of Impagliazzo and Williams [5, Definition 4.5]. Their Theorem 4.6 uses the same choice between restricting to a large intersection and removing one thin side. Their argument on this tree already gives an asymptotic quadratic logarithmic bound. Lemma 2 uses a changing threshold tied to the current candidate count, yielding an explicit side guarantee for any number of parties.

#block(breakable: false)[*Proposition 5 (finer bound).* Put $L(1)=1$ and, for $s>=2$, put
$ L(s)=L(s-1)+L(ceil(s/2)). $
There is a rectangle decision list with at most $L(s)$ entries returning the winning record. Each side of a constant-winner subrectangle can in fact retain fraction $1/L(s)$, giving $2^N <= L(s)$ for XOR avoidance with $s$ candidate records.]

*Proof.* At a leaf use one universal entry with that candidate's label. At an internal node intersect every entry of the yes list with the test rectangle, then append the no list. The result is correct on every input reaching the node. The recurrence bounds its length since $L$ is increasing. Only the yes branch needs an intersection; taking the complement of a rectangle is unnecessary.

For any list of length $r$ covering the current product, if the first entry retains at least $1/r$ on every side, take it. Otherwise delete one thin side portion as in Lemma 2 and recurse on the suffix. This loses at most a factor $r$ on each side in total. Apply Lemma 4. For example, $L(4)=6$, so four records permit at most two rows, whereas the simpler bound gives three. Also $L(s)<=s L(ceil(s/2))$ for $s>=2$, by summing the increments from $1$ to $s$. Hence this refinement never weakens Theorem 3.

= Formal verification

In Lean, `RectangleOrders.lean` proves Lemma 2 and Theorem 3 for an arbitrary party index type. `avoidance_volume` proves the two-party projection bound for a forbidden matching on each row, and `xor_bound` combines it with stabilization for bitwise XOR. In `PrivateProtocols.lean`, `Protocol.splice` proves the transcript rectangle property and `Contest.record_cover` counts short winning records. `protocol_xor_bound` derives the two-party inequality from binary protocol trees, asymmetric comparisons, a key beating all others on each input and a decoder using only the winning record.

= References

#let refitem(i, authors, title, url) = block(above: 0.5em, below: 0.5em)[\[#i\] #authors #link(url)[#emph(title)] ]
#refitem(1, "O. Korten and T. Pitassi.", "Strong vs. Weak Range Avoidance and the Linear Ordering Principle. ECCC TR24-076, 2024.", "https://eccc.weizmann.ac.il/report/2024/076/")
#refitem(2, "A. C.-C. Yao.", "Some Complexity Questions Related to Distributive Computing. STOC, 1979.", "https://doi.org/10.1145/800135.804414")
#refitem(3, "P. Papakonstantinou, D. Scheder and H. Song.", "Overlays and Limited Memory Communication. CCC, 2014.", "https://doi.org/10.1109/CCC.2014.37")
#refitem(4, "M. Göös, P. Kamath, T. Pitassi and T. Watson.", "Query-to-Communication Lifting for Pᴺᴾ. ECCC TR17-024, 2017.", "https://eccc.weizmann.ac.il/report/2017/024/")
#refitem(5, "R. Impagliazzo and R. Williams.", "Communication Complexity With Synchronized Clocks. CCC, 2010.", "https://www.ias.edu/sites/default/files/math/csdm/09-10/rimpagliazzo_communication_complexity_and_synchronized_clock.pdf")
