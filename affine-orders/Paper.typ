#set document(title: "A quadratic bound on the rank needed to fix a minimum under private affine queries", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#align(center)[#text(size: 19pt, weight: "bold")[A quadratic bound on the rank needed \ to fix a minimum under private affine queries]

Daniel Berlin#footnote[The finite minimax and supermodularity arguments are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/affine-orders")[github.com/dberlin/random-agent-research/tree/main/affine-orders].] \
17 December 2026]

*Abstract.* Suppose each key in a finite set makes adaptive affine queries over a finite field before learning the identity of its rival. The two transcripts and keys determine a comparison, and the comparisons give a strict linear order on every input. If the least key's queries have rank at most $t$ on each input, an affine restriction of codimension at most $42t^2$ fixes both the least key and its transcript. Thus finding a missing element of a table of $N$ field elements requires $t>=sqrt(N/42)$, even when a query can involve the whole table. For coordinate queries this improves the bound $N=O((t+1)^3)$ of [2, Theorem 5] and removes the bound on losing paths. The proof assigns fractional prices to intersections of observation spaces and carries the prices through successive restrictions.

= Introduction

In the reduction of range avoidance to the linear ordering principle by Korten and Pitassi [1, Lemmas 11–12], the compared objects jointly determine the information to be inspected. Consider instead the following division of labor. A key may adapt its questions to earlier answers but not to the rival key. Once the transcripts are available the comparator has no further access to the input. Computation between questions is free. An answer, if required, is a function of the winning key and transcript; any further observations by its decoder count as private observations. We require an actual strict linear order on the fixed nonempty finite key set at every input. We do not allow a violation of transitivity as an alternative answer.

On a nonempty finite-dimensional affine space over a finite field, questions ask for the values of affine forms. The *rank* of a path is the dimension of the span of their linear parts on the translation space. Redundant questions cost nothing. A *record* consists of a key together with its complete transcript. Its activation set consists of the inputs giving precisely that transcript. By determinism this is the solution set of the equations on the path: these answers force the same next question at each step. Only records that win somewhere will be used.

*Theorem 1.* If every actual winning path has rank at most $t$, some nonempty affine subspace of codimension at most $42t^2$ has a constant winning record. The same conclusion holds within any initial affine restriction, using ranks and additional codimension relative to that restriction.

*Theorem 2.* On a product of nonempty finite sets, if a winner observes at most $t$ coordinates, fixing at most $42t^2$ coordinates suffices to make the winning record constant, also inside each initial coordinate restriction.

In Theorem 2 one coordinate can be an entire word. In Theorem 1 one question can involve every coordinate. Both bounds depend only on the information gathered by winners, regardless of the size of the key set.

== Consequence for missing values

Let the input be $N$ independent elements of a field of size greater than $N$, and require the winning record to give a field element not occurring in the input. On a nonempty affine space a coordinate projection is constant or surjective. Codimension less than $N$ leaves a nonzero translation direction and hence at least one surjective coordinate. If the output were constant there, that coordinate could be set equal to it. This proves
$ N <= 42 t^2. $
The same argument for Theorem 2 uses any unfixed row. In particular for $N=2^n$ and $(n+1)$-bit rows we may identify the word alphabet with the field of size $2^(n+1)$ and allow arbitrary linear combinations over this field. One can instead count scalar bit observations over the binary field: if every projection to a whole row were proper, each would satisfy one nontrivial equation. Their disjoint supports give $N$ independent equations. The full product hypothesis matters; a projection onto a proper subset of a larger output alphabet need not allow planting the proposed answer.

The coordinate argument in [2, Theorem 5] fixes $O(t^2)$ blocking rows at each of $O(t)$ steps. Here we charge a fraction of a dimension at a time. For Boolean inputs the codimension of a smallest constant affine restriction is the parity kill number [3], here applied to a record-valued function. The intersection statistic below also occurs in strong subspace designs [4]. We use a distribution selected by a comparison game rather than a construction of a design. Maximizing a surplus before passing to a quotient has a related precedent in the subgroup argument of Christ [5, Section 3].

= A comparison game in the residual space

Work inside a current restriction. Write $E$ for the dual of its translation space, $W_v$ for the residual observation span of record $v$, and $d$ for dimension. In the coordinate case read $E$ as the set of free coordinates, spans as subsets, sums as unions, and $d$ as cardinality. In either case independent spans allow simultaneous replay: combine the prescribed functionals on a direct sum, then extend to a basis, or prescribe the values on disjoint coordinate sets. In particular the order on any simultaneously replayable triple is transitive. Comparisons on incompatible records can be oriented arbitrarily, with no requirement of global transitivity. Write $w(x,y)=1$ when the two spans have zero intersection and $x$ precedes $y$, and zero otherwise. Thus a pair with nonzero intersection scores zero in both directions. Two different records of the same key cannot replay together.

Use records winning somewhere on the present domain, and for now omit those with zero residual span. If none remain the winner is constant: all records that ever win are active everywhere, and each comparison is fixed. Otherwise $t>=1$. A *reply* to $x$ is a record $y$ in the retained family with $W_y ∩ W_x=0$ that precedes $x$.

*Lemma 3 (prices).* Some retained record $v$ and some distribution $p$ on the subspaces $U$ of $E$ give a function
$ phi(S) = 20t bb(E)_(U ∼ p) (d(S ∩ U))/(max(1,d(U))) $
such that $phi(W_y)>=1$ for every reply $y$ to $v$. In particular $phi(0)=0$, $phi(E)<=20t$ and $phi$ is monotone and supermodular:
$ phi(A)+phi(B) <= phi(A ∩ B)+phi(A+B). $

*Proof.* Supermodularity follows by the dimension identity and $(A ∩ U)+(B ∩ U) subset.eq (A+B) ∩ U$. Suppose no such record exists. Finite minimax [6] applied separately to each record $x$, with the test subspace maximizing and the reply minimizing the displayed price, gives a distribution $q_x$ on replies satisfying
$ bb(E)_(y ∼ q_x) d(W_y ∩ U) < d(U)/(20t) quad "for every nonzero" U. $
Indeed an empty reply set already proves the lemma. Otherwise the maximum over test mixtures is attained by compactness, so failure to reach one gives a strict inequality. The zero test contributes zero. Call any law satisfying this inequality thin. Convex mixtures of thin laws remain thin.

Play a second finite game: action $x$ draws from $q_x$, with payoff the expected value of $w$ on its draw and the other player's independent draw. The two payoffs sum to at most one, including ties. By minimax some mixture $P$ of these laws holds each action to at most $1/2$. Write $s(x)=bb(E)_(z ∼ P) w(x,z)$. Thus $bb(E)_(y ∼ q_x) s(y)<=1/2$ for each $x$, and $bb(E)_P s <= 1/2$.

Fix a reply $y$ to $x$. Unless $W_z$ meets $W_x+W_y$ nontrivially, all three records replay together. Transitivity then implies $w(x,z)<=w(y,z)$. The exceptional probability under $P$ is strictly below $2/20$, by thinness and the fact that a nonzero intersection has dimension at least one. Averaging over replies gives $s(x)<1/2+2/20=3/5$.

Draw $x,y,z$ independently from $P$. The first two spans are disjoint with probability $2 bb(E)_P s$, since exactly one record scores on such a pair. This is positive: thinness bounds the probability of a nonzero intersection by $1/20$. Conditional on any disjoint first pair, the third span misses their sum with probability at least $9/10$. On a direct triple the three records are distinct, since each has positive rank. One precedes both others. Counting the three possible choices of that record gives
$ 9/10 dot 2 bb(E)_P s <= 3 bb(E)_P s^2 < 3 dot 3/5 bb(E)_P s, $
a contradiction. Here $bb(E)_P s^2$ denotes the mean of the squared score: given the first record, the other two draws are independent.
#h(1fr) $square$

= Retaining prices after a restriction

Start with $psi=0$ and maintain a monotone supermodular function on the residual subspaces with $psi(0)=0$ and $psi(S)<=d(S)$. Take $v,phi$ from Lemma 3. Write $H=psi+phi$. Among all $A$ containing $W_v$ choose one maximizing $H(A)-d(A)$. Fix the observations in $A$ to their values on an input witnessing the win of $v$. The restriction is nonempty and $v$ is now always active. The new dual is $E slash A$; for $S$ containing $A$, put
$ psi'(S slash A)=H(S)-H(A). $
This is monotone and supermodular by the subspace correspondence, and maximality gives $psi'(S slash A)<=d(S)-d(A)$. For coordinate sets this step deletes $A$ from the remaining universe.

*Cost.* Comparison with $W_v$ gives $d(A)-H(A)<=t$. Consequently
$ d(A)+psi'(E slash A) <= psi(E)+21t. $
Summing cancels the intermediate prices, so $k$ steps have fixed at most $21t k$ dimensions. This is an amortized bound; a single step can spend prices accumulated earlier.

*Progress.* Follow any record winning somewhere after this step. It also won somewhere before the step. Its old span $W$ cannot have been zero: such a record would have been active and lost to $v$ at the pivot witness, and would still lose throughout the new domain. Write $W'=(A+W) slash A$ and $j=d(W ∩ A)$. Supermodularity gives
$ psi'(W') >= psi(W) - psi(W ∩ A) + phi(W)-phi(W ∩ A). $
If $j>=1$, the last difference is nonnegative and the old price lost is at most $j$. Since $d(W')=d(W)-j$, the quantity
$ 2d(W)-psi(W) $
drops by at least $j$. If $j=0$, the record is distinct from the positive-rank pivot, disjoint from it and ahead of it wherever the record wins. It is a reply. Its price increases by at least one by Lemma 3, so the same quantity drops by at least one in this case as well.

The quantity lies between $d(W)$ and $2d(W)$. After $2t$ steps any surviving winner therefore has rank zero. The stopping rule gives a constant record, and the cost bound is $42t^2$. This also covers $t=0$ without a game. Taking the initial domain to be any given restriction proves both theorems. #h(1fr) $square$

= Formal verification

The Lean proofs use finite lattices with modular rank. `Prices.lean` proves Lemma 3 using finite minimax, and `Flats.lean` verifies supermodularity, amortized cost and progress. In `AffineOrders.lean`, `Model.stabilize` proves the $42t^2$ bound for records satisfying independent gluing and comparison stability. `Model.avoidance` derives the numerical bound from the planting property. `Replay.lean` proves gluing and planting for coordinates and for linear functionals with a spanning family of evaluation points.

= References

#let refitem(i, authors, title, url) = block(above: 0.5em, below: 0.5em)[\[#i\] #authors #link(url)[#emph(title)] ]
#refitem(1, "O. Korten and T. Pitassi.", "Strong vs. Weak Range Avoidance and the Linear Ordering Principle. ECCC TR24-076, 2024.", "https://eccc.weizmann.ac.il/report/2024/076/")
\[2\] _Range avoidance reduces to linear ordering on $2n+O(log n)$-bit keys._ Theorem 5.
#refitem(3, "R. O'Donnell, X. Sun, L.-Y. Tan, J. Wright and Y. Zhao.", "A composition theorem for parity kill number. 2013.", "https://arxiv.org/abs/1312.2143")
#refitem(4, "V. Guruswami and S. Kopparty.", "Explicit Subspace Designs. ECCC TR13-060, 2013.", "https://eccc.weizmann.ac.il/report/2013/060/")
#refitem(5, "M. Christ.", "The optimal constants in Hölder–Brascamp–Lieb inequalities for discrete Abelian groups. 2013.", "https://arxiv.org/abs/1307.8442")
#refitem(6, "M. Sion.", "On general minimax theorems. Pacific Journal of Mathematics, 1958.", "https://doi.org/10.2140/pjm.1958.8.171")
