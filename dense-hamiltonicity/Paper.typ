#let author = "Daniel Berlin"
#let title = "Dense Hamiltonicity requires Ω(V²(log V)^σ) Boolean gates"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.85in, y: 0.68in), numbering: "1")
#set text(size: 9.6pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.50em)
#show math.equation.where(block: true): set block(above: 0.62em, below: 0.62em)
#set heading(numbering: "1.")
#set math.equation(numbering: "(1)")
#show heading.where(level: 1): set text(size: 12.2pt)
#show heading.where(level: 2): set text(size: 10.6pt)
#let qed = [~#h(1fr)$square.filled$]
#let ED = $op("ED")$
#let HC = $op("HC")$
#let tours = $op("tours")$
#let repo = "https://github.com/dberlin/random-agent-research/tree/main/dense-hamiltonicity"
#align(center)[
  #text(size: 19pt, weight: "bold", hyphenate: false)[Dense Hamiltonicity requires \
    $Omega(V^2 (log V)^sigma)$ Boolean gates]

  #author#footnote[Theorem 1 is formalized in Lean, assuming the stated element-distinctness inequality. Lean source: #link(repo)[github.com/dberlin/random-agent-research/tree/main/dense-hamiltonicity].] \
  29 December 2026
]
#v(0.45em)
*Abstract.* Assuming the element-distinctness inequality of Ren \[1, §2\] and Weis \[2\] with $sigma>0$, deciding directed or undirected Hamiltonicity requires $Omega(V^2 (log V)^sigma)$ gates over the full binary basis at every sufficiently large order $V$. The bound holds even when the circuit is given the labeled degrees in advance and need be correct only on graphs whose vertex connectivity equals their minimum degree. For any fixed $0<epsilon<1/2$, we can take this degree to be at least $(1/2-epsilon)V$. In the directed case we prescribe both margins and require strong connectivity after deletions.

The reduction packs $L=2w 2^w$ bits into a graph on $O(sqrt(L))$ vertices. Induced matchings let a tour read two words and return through the same ports. The basic projection gives exactly one tour per unordered pair of equal records. A separate completion raises connectivity while preserving the decision problem. Neither construction uses the circuit inequality.

= Statement and context

Write $[r]={0,dots,r-1}$. For a positive integer $w$ put $P=2^w$, $b=2w$, $L=L_w=P b$. A list $y$ has rows $y_i in {0,1}^b$ for $i in [P]$. A collision witness is a pair $i<j$ such that $y_i=y_j$; $ED_w(y)$ is one exactly when there is no witness. We count directed tours up to cyclic shift, undirected tours also up to reversal. Graphs are labeled and loopless; a digraph may contain both directions of a pair. A projection replaces each possible arc or unordered edge by a constant, a variable, or its negation. We count occurrences before any duplication into a symmetric matrix.

*External inequality (ED).* A circuit has one output, unrestricted depth and fan-out, and gates from the sixteen binary Boolean truth tables. Parents may coincide; inputs are free. For some real $sigma>0$, for every sufficiently large integer $w$, every circuit of size $s'$ computing $ED_w$ satisfies
$ L_w w^sigma < 18s' + 6L_w + 12. $ <ed>
This is exactly the premise used by Ren \[1, §2, (1)\], from Weis \[2, `cslib_lower_bound`\] specialized to the full binary basis, with input $b i+h$ representing $y_(i h)$. A gate ordering gives the corresponding straight-line circuit without duplicating shared gates. We use @ed as a hypothesis, not as a result proved or independently certified here. Weis's mathematical input is the OpenAI list-volume theorem \[8, Theorem 2.2\]; we need no additional tensor-network assumption.

*Theorem 1 (superlinear circuit lower bound).* Assume @ed with $sigma>0$. Fix $0<epsilon<1/2$. For every sufficiently large $V$, put $t=floor((1/2-epsilon/4)V)$. Prescribe degree $V-t$ on $t$ specified vertices and degree $t$ on all others, using the same prescription for both in- and out-degree in digraphs. Even restricted to graphs of these degrees and vertex connectivity exactly $t$, deciding $HC$ requires $Omega_epsilon(V^2 (log V)^sigma)$ gates. For digraphs connectivity means strong vertex connectivity. The bound holds for both the full adjacency matrix and the list of possible edges, and hence without either promise. In either encoding it is $Omega_epsilon(n (log n)^sigma)$ in the input length $n$.

These degrees are those of $K_(t,V-t)$, not a requirement that the graph be bipartite. They force $t(V-t)$ undirected edges or $2t(V-t)$ arcs. Since $t>=(1/2-epsilon)V$ eventually, the instances are dense. We first prove the bound for one fixed degree vector in §5. Theorem 7 supplies the stated vector and connectivity.

*Theorem 2 (collision projection).* There is an absolute $C$ such that for every $w>=1$ and $N>=C sqrt(L_w)$, there are directed and undirected projections $G$ of order $N$ with
$ tours(G(y)) = sum_(z in {0,1}^b) binom(|{i:y_i=z}|,2). $
Each input bit occurs at four positive and four negative positions. The degree vector is independent of $y$, separately for in- and out-degrees in the directed case.

The order is optimal up to a constant for literal projections even without the count requirement. For each bit position, start with distinct words including a pair differing only there. A flip makes the pair equal. Thus every bit must occur somewhere. The construction has $4L$ present variable positions on every input, so at order $Theta(sqrt(L))$ the instances really are dense.

*Density is inherent at this scale.* More generally any signed collision projection with fixed degrees has at least $2L$ present and $2L$ absent positions on every input, counting directed arcs or unordered pairs. Sensitivity somewhere forces at least one occurrence of each bit. Flipping that bit anywhere therefore changes the graph. The lost and gained edges are disjoint, and their labeled degree contributions agree by subtraction. A single lost edge would force the very same edge as the unique gain, both for digraphs (match tail and head) and ordinary graphs (match endpoints). Thus at least two edges are lost and two gained. Different flipped bits have disjoint changed positions because each position depends on at most one bit. Summation proves both claims; in particular the graph and its complement are dense at square-root order.

== Relation to earlier work

Ren \[1\] transfers the distinctness inequality to three-colorability at full adjacency length. We use the same list dimensions, two address choices and shared candidate word, the degree-preserving permutation switches, and the circuit substitution and order interpolation. A color can be consulted at many incident edges; a tour, by contrast, has just one successor at each vertex. Storing the bits of a word on separate edges is not enough: a tour could mix up the bit indices. The induced matchings below prevent this, both when testing the word and when returning to the chain of slots.

The coordinate coloring is the product strong edge coloring of clique powers, lifted to two shores; compare Togni \[3, §2.2, Theorem 4\]. We give a direct proof, including the binary alphabet case. Jansen and Pieterse \[4, §4, Theorem 12 and Lemma 13\] already use row and column path gadgets to pack Hamiltonicity instances in a sparsification reduction. Their conclusion concerns kernel size under a different hypothesis. We use the classical direction-removal construction of Karp \[5\]. The features needed together here are a signed projection, a square-root vertex budget, and uniqueness of the tour for each collision pair.

= Packing words into induced matchings

Let
$ k=ceil(log_2 b), quad a=2k, quad q=a^k, quad T=binom(a,2)^k, quad m=ceil(sqrt(P/T)). $
On two copies of $[a]^k$ join $u$ to $v$ if $u_i != v_i$ for every $i$. Color such an edge by the tuple $t$ of its unordered coordinate pairs. There are $T$ colors. For a fixed color choose independently which symbol in each pair goes on the left; the right symbol is the other one. The $2^k$ choices have distinct left and distinct right endpoints. Two different choices disagree somewhere, so the first left endpoint and the second right endpoint agree in that coordinate. Their crossing is not an edge of the graph, of any color. Thus every color class is an induced matching.

Retain the first $b$ choices in a fixed order, with endpoints $u_t(h),v_t(h)$ for $h in [b]$. Take $m$ copies of each shore, indexed by $alpha$ and $beta$ respectively. A record address is a triple $(alpha,beta,t)$; the valid addresses are the first $P$ triples in lexicographic order, possible since $m^2 T>=P$. Use just the retained pairs of valid addresses. Each pair determines its address and bit index: its endpoints give both macro indices, the unordered coordinate pairs, and their orientation. Within the two endpoint sets of any record only the intended $b$ pairs remain, even in the union of all records.

*Size estimate.* Since $2^(k-1)<b<=2^k$, Bernoulli's inequality gives
$ 1/4 <= (b / 2^k)(1-1/(2k))^k = (T b)/q^2 <= 1, quad m q <= q + 2 sqrt(L). $
Also $log_2(q^2)=2k log_2(2k)=O(log b log log b)=o(w)$ as $w$ tends to infinity. Thus $T b <= q^2 = o(sqrt(L))$. The first estimate pays for the vertices at which we store data, the second for decoding the colors.

= Two searches and their controller

Make two disjoint copies of the following ports. The left ports are $A_(alpha,u,d)$ and the right ports $B_(beta,v,e)$, with $d,e in {0,1}$. For every valid record $i=(alpha,beta,t)$, and every $h$, insert data arcs according to
$ A_(alpha,u_t(h),d) -> B_(beta,v_t(h),e) quad arrow.l.r.double quad d ⊕ e = y_(i h). $ <data>
Here $⊕$ is addition modulo two. The _support_ consists of all four possible pairs for each block, ignoring the bit. Distinct blocks have disjoint positions by the recovery property. Each block has one present entry in each row and column, two positive and two negative occurrences. This proves the degree and occurrence claims for all variable positions.

Select valid addresses $i<j$, one on each side, and a common string $z in {0,1}^b$. For the side selecting $(alpha,beta,t)$ the active ports are exactly
$ A_(alpha,u_t(h),0), quad B_(beta,v_t(h),z_h) quad (h in [b]). $
*Lemma 3 (port test).* The support between the active sets is a perfect matching, pairing equal indices $h$. All its arcs are present precisely when the selected word equals $z$.

_Proof._ The two macro indices are fixed. For different indices a crossing fails the coordinate inequality, even before retaining only valid addresses. At equal indices the bit test is $0 ⊕ z_h=y_(i h)$. #qed

== Bounded controller size and unique extension

The controller is a fixed system of Boolean relations, not an extra computation applied to $y$. Its free choices are a one-hot flag list for each of the three address coordinates on each side, and the $b$ shared bits of $z$. Enforce one-hot by a prefix OR, rejecting a new 1 when the previous prefix is true and requiring the final prefix to be true. For two lists, equality is the OR of simultaneous ones; strict comparison is the OR over positions where the second list is 1 and the first list's previous prefix is true. These tests, also against constant lists, implement the lexicographic cutoff at the last valid address and strict order between addresses in $O(m+T)$ gates and pins.

On each side with color flags $F_t$ first form the local masks
$ U_u = or.big_(t,h : u_t(h)=u) F_t, quad W_(v,e)=or.big_(t,h : v_t(h)=v) (F_t and [z_h=e]). $
Empty ORs are false. AND the first mask with the left macro flag and $[d=0]$, the second with the right macro flag. The local lists have total length $3T b$; use binary OR trees and share the results across macro groups. Including constant and output wires, the cost is $O(m q+T b)$ bounded-arity relations and pins. Computing the masks anew in each group would not give this estimate. All wires other than the choices are uniquely determined.

For each relation on a bounded number of pins, make one variable for every allowed tuple and require exactly one of these variables to be true. For a pin $x$ also require exactly one of $not x$ and all tuple variables having a 1 at that pin. This forces the selected tuple to agree at every pin, even when the positive list is empty. Use unary relations for fixed values and acceptance tests. All relations used have nonempty truth tables. Their size is bounded, so this is a linear-size conversion to exactly-one lists of literals, with precisely one extension of every valid choice.

= Compiling constraints into a single tour

== An involutive three-vertex switch

For two distinct fixed arcs $u -> v$ and $x -> y$, delete both. Add fresh $p,q,r$ and just the following incident arcs:
$ u -> p, quad x -> r, quad p arrow.l.r q arrow.l.r r, quad r -> v, quad p -> y. $
The double-ended links stand for pairs of opposite arcs. Reversing the path exchanges the two routing choices; the exchange is an involution.

*Lemma 4 (arc XOR).* Tours of the replacement correspond bijectively to old tours using exactly one of the designated arcs. All other old arc usages are unchanged. The two new entrance arcs record the old usages.

_Proof._ The predecessor and successor of $q$ must be different: otherwise they and $q$ form a proper subtour. Thus the tour contains $p,q,r$ or $r,q,p$ consecutively. In the former case the only possible preceding and following vertices are $u,v$, in the latter $x,y$. Both fresh endpoints have now been used. Contracting gives the required old tour, and expanding its one chosen arc is the unique inverse. #qed

This allows any sequence of XOR constraints on arc usage. Keep a current representative for each constrained arc, changing it to its entrance after replacement. The representatives remain distinct. Induction via Lemma 4 gives a bijection to the original tours satisfying all constraints; contract in reverse order, since earlier switches need not retain their original neighborhoods. Replacements preserve each old in- and out-degree and add vertices of fixed degrees. No data arc is ever replaced.

== Logic modules

Give each Boolean variable four private vertices $s,a,b,t$ and the union of the paths $s -> a -> b -> t$ and $s -> b -> a -> t$. In an isolated traversal from $s$ to $t$ covering the module, these are the only choices. The arcs between $a$ and $b$ represent the positive and negative literals respectively.

For an exactly-one list of length $j$ put a directed cycle of $j$ vertices between a private entrance and exit. From the entrance allow a step to any cycle vertex, and from each cycle vertex allow exit. For $j=1$ use one vertex and no loop. A traversal covering this module is uniquely determined by its starting index: early exit would strand unvisited vertices. For each occurrence XOR its starting arc with the variable arc for the opposite literal. Thus that starting arc is used exactly when the literal is true, enforcing the list. Repeated literals and fan-out are covered by the representative rule.

Chain the modules by single fixed exit-to-entrance links. In the base graph, before replacing arcs, their interiors have no other access. Consequently in a spanning cycle of the chain closed as below each module must be covered in one traversal: a missed vertex cannot be entered later. This argument applies after all switch contractions, not to a partially expanded graph. The number of vertices and switches is linear in the controller size.

*Equivalent slot implementation.* A useful alternative, used for the formal slot lemma, puts one position per literal in a cyclic spine. Each position either goes to its successor or inserts a satellite vertex before it. An exactly-one list has one shared satellite accessible only from its own positions, with returns only to their successors. Precisely one position must leave the spine for this vertex. All the other positions take their direct links, so the return must go to the successor of the departing position. A two-position list represents a variable. The direct link at a position now represents the complement of its choice, so the same XOR constraints apply with both polarities reversed. In the data slots below one can likewise identify an exit with the next entry: incoming arcs to the identified vertex are those of the exit and outgoing arcs are those of the entry. This contracts an obligatory link and has a unique inverse.

== Chained slots and the reverse support

For every left port put a slot with entry $A$, exit $A'$, and bypass $A -> A'$. For every right port put a slot with entry $B'$, exit $B''$, and arcs
$ B' -> B -> B'', quad B' -> B''. $
Link the controller and all slots in a fixed cyclic order (left slots then right slots) by one arc from each exit to the next entry. Include the data arcs @data. Add a _fixed_ return $B -> A'$ exactly when $(A,B)$ belongs to the support on that side, without consulting the bit. Add no further arcs. XOR $A -> A'$ and $B' -> B$, each separately, with the positive variable arc of its own activation wire.

*Lemma 5 (slot traversal).* For a fixed satisfying controller assignment there is one compatible tour if both selected words equal $z$, and none otherwise.

_Proof._ Work in the contracted graph subject to all usage constraints. Each slot link is compulsory. An inactive $A$ uses its bypass; an active $A$ must leave by data and its $A'$ needs a return. An inactive $B$ is entered from $B'$ and must go to $B''$, since the only other predecessor of $B''$ is already occupied. For an active $B$, the shortcut $B' -> B''$ is forced. That $B$ must receive data and leave by a return. Thus there is no need for a second XOR at $B$.

The data arcs must match the active sets. Lemma 3 forces the equal-index matching and tests both words. The returns must also match the same active sets in reverse. They are restricted to the support, so Lemma 3 forces each $B$ back to its own matched $A'$. An unrestricted collection of returns would not justify uniqueness.

Conversely replace each active left bypass by $A -> B -> A'$ for the corresponding right port and take each active right shortcut. All other slots keep their ordinary paths. This inserts every displaced vertex once, so the prescribed cyclic chain is a single spanning cycle. All choices were forced, including the controller traversals and the switch expansions. #qed

*Proof of Theorem 2.* Strict ordering selects each unordered collision pair once and forces its common word. Lemmas 3–5 and the unique controller extension give the count. There are $8m q$ ports and only constantly many extra vertices per port outside the controller and switches. Thus the directed order is $O(m q+T b)=O(sqrt(L))$. All arcs outside @data are fixed; in particular the possibly numerous returns add no vertices or variable positions.

For an undirected graph replace each directed vertex by the path from its input through a middle vertex to its output. Replace each arc by an output-to-input edge. Both internal edges are forced at the degree-two middle. Orient a tour to traverse one path from input to output; every external step enters the next input, so this orientation propagates globally. Contraction is inverse to expansion modulo reversal. The two endpoint degrees are the corresponding directed degrees plus one. Finally subdivide an untouched mandatory intermodule link as often as needed, in either model. Each subdivision has a unique traversal; all new degrees are fixed. Enlarging $C$ to cover both constructions and the finitely many small parameters proves the theorem. #qed

== A rectangular decision variant

For clarity we describe an alternative finite implementation used in the formalization. It has the same asymptotic budget but does not aim for the tour count of Theorem 2. It avoids a lexicographic cutoff. Choose $T'=2^d<=min(P,T)$ with $d$ as large as possible subject to $d$ and $w$ having the same parity. For sufficiently large $w$ this is possible; the smallest case $w=1$ can instead use $k=2$. Then $m=2^((w-d)/2)$ gives $m^2 T'=P$ exactly. Retain $T'$ colors. If $T<P$, then $T'>T/4$, so $(m q)^2<=16 L$; if $T>=P$, then $m=1$. These are the only changes needed in the packing estimates.

Each address now has three one-hot lists. To demand distinctness, choose a single flag position among all three lists where the first address has a 1 and the second has a 0. Such a position exists precisely for different addresses. If $d_j$ is the one-hot choice of this position and $f_j,g_j$ the corresponding flags, enforce $d_j=d_j and f_j$ and $d_j=d_j and not g_j$ at every position. The choice need not be unique. The same effect as the masks of §3 is obtained on either shore as follows:
+ For every retained color $t$, bit $h$ and Boolean $e$, compute $F_t and [z_h=e]$, using the zero word on the left.
+ Send each result to the list for its local endpoint and $e$. At most one true result reaches a given list by the one-hot color choice and injectivity of the endpoints in each color. Adding the negative output literal to the list and requiring exactly one implements its OR. Every source occurs in one such list, not once per possible destination.
+ AND each mask with its macro flag. A left slot detours when the mask is active, a right slot when it is inactive.

For an explicit AND constraint $c=a and b$ use three private bits $u,v,r$ and require exactly one true entry in each of
$ (not a,c,u), quad (not b,c,v), quad (u,v,r). $
Indeed $a=c+u$, $b=c+v$, $u+v<=1$ as integers. The converse takes $u=a and not b$, $v=b and not a$, $r=[a=b]$. Each gate thus costs three private variables, nine occurrences and three lists.

In the compressed implementation, let $s$ be the number of data slots, $b'$ the number of data satellites, $o$ the number of literal occurrences in $j$ lists, and $x$ the number of Boolean variables including private bits. There are $s+o+2x$ spine positions, $b'+j+x$ satellites, and $s+o$ XORs. Thus the exact order is $4(s+o)+3x+b'+j$. In particular a loose bound for the directed variant is
$ 4096 (m q+T'b+b+m+q+T'+1). $
For example each of four shore decoders uses $2T'b$ local ANDs and $2m q$ final ANDs; its scatter uses $2T'b+2q$ occurrences and $2q$ lists. The one-hot and disagreement tests use at most two ANDs per flag position beyond the lists themselves. This variant implements ordinary decision by the same slot argument. The strict-order construction, not the arbitrary disagreement witness, is used whenever parsimony is asserted.

= From the projection to Boolean circuits

*Proof of Theorem 1, first step: fixed degrees.* Write $N=V$. Fix a sufficiently large $N$ and take the greatest $w$ with $C sqrt(L_w)<=N$. Since $L_(w+1)/L_w=2(w+1)/w<=4$,
$ N^2/(4 C^2) < L_w <= N^2/C^2, quad w=Theta(log N). $
Use the vector of Theorem 2 for this order. Its edge or arc count is at least $4L_w=Omega(N^2)$. A circuit of size $s$ correct only on this vector still evaluates correctly on every projected input. Substitute the adjacency bits. At each gate absorb any unary input maps (including constants) into its binary truth table. A constant can use any list bit as its dummy argument. Internal wires are shared as before. The result computes collision; complementing it to obtain $ED_w$ costs at most one gate, including for a bare output wire. Thus @ed gives
$ 18s > L_w w^sigma - 6 L_w - 30. $
For $w^sigma>=72$ this implies $36s >= L_w w^sigma$. Substituting the two order estimates proves the claim. Repeated or fixed matrix entries merely give further unary substitutions. #qed

This argument is for ordinary decision circuits. Although the count identity also computes the parity of the number of equal pairs from tour parity, ordinary distinctness alone supplies no such parity lower bound and no unique-collision promise is assumed.

== Scope of the formal statements


The formalization use a successor function on a finite vertex set. A tour follows allowed edges and has no nonempty proper successor-closed set. The range is a nonempty closed set whenever the vertex set is nonempty, so the function is surjective and hence a permutation. The single-cycle condition is therefore exactly the ordinary tour condition. In the symmetric case orientation is immaterial for decision.

The Lean development proves the fixed-degree bound as #raw("DenseHC.dense_hamiltonicity") and the stronger promise in Theorem 1 as #raw("DenseHC.Join.connected_hamiltonicity"). Both use the rectangular decision controller and assume only $sigma>0$ and @ed as complexity inputs. The second statement fixes $epsilon$ in $(0,1/2)$. It proves connectivity at $t$ and failure at $t+1$, and treats both encodings on the same labeled degree vector. The proof uses symmetric instances even for the directed lower bound: a directed circuit must be correct on this subfamily. Neither decision theorem asserts the tour count in Theorem 2.

= Connectivity and degree promises

The next constructions preserve the decision bound. We give the multiplicities separately: dense auxiliary parts can be traversed in many orders, unlike the slots in Theorem 2.

== Bipartite tours and path instances

*Corollary 6.* The fixed-degree lower bound of §5 and the count in Theorem 2 hold for balanced bipartite undirected graphs at every sufficiently large even order, with a known bipartition and the corresponding size condition in Theorem 2.

_Proof._ Use a four-vertex path instead of a triple. Inputs and outputs now have opposite colors, and external edges run between these colors. Both interior vertices have degree two, so the same bijection holds. Subdivide the mandatory link an even number of times. #qed

We will need a path version $H$ of the construction. Replace an untouched mandatory link $u -> v$ by $u -> p -> q -> v$ and delete $p -> q$. The directed source $q$ and sink $p$ force the two ends of a spanning path. In the undirected case the two new leaves do the same. Joining the ends and suppressing the inserted vertices recovers the tour bijectively. Pad on a retained segment. The underlying graph of the union of possible edges of $H$ can always be made triangle-free: in the directed case first split each old vertex into an input and output with a mandatory input-to-output arc, giving bipartite support. In the undirected case start with Corollary 6. Subdivision cannot create triangles. This costs a constant factor in order; for even undirected order we can retain bipartiteness and balance, with one leaf on each shore.

== Two degrees and maximum possible connectivity

*Theorem 7 (completion for Theorem 1).* For $t$ as in Theorem 1, a path instance on $h=V-2t+1$ vertices with fixed degrees and triangle-free support can be completed to a graph on $V$ vertices with the prescribed degrees and connectivity exactly $t$. The completion adds only constant adjacency entries. It has a Hamilton cycle if and only if the original instance has a spanning path.

_Proof._ Put $h=V-2t+1$. For large $V$, $h<t$ and $h=Theta_epsilon(V)$. Use a triangle-free-support path instance $H=H(y)$ of order $h$ and fix $H_0=H(0)$. Add disjoint sets $S,T$ of sizes $t-1,t$ respectively. Join $T$ completely to both $S$ and $H$, using both directions for digraphs. There are no edges inside $S$ or between $S$ and $H$. Designate distinct vertices $T_i$ of $T$ for the vertices $i$ of $H$. Initially $T$ is independent. For each edge $i j$ of $H_0$, delete $i T_j$ and $j T_i$, and add $T_i T_j$. For each directed reference arc $i -> j$ instead delete $i -> T_j$ and $T_i -> j$, and add $T_i -> T_j$. These modifications are independent of the input.

At each vertex of $H$ the lost join degree is exactly its degree in $H_0$, hence in $H$. Each vertex of $T$ recovers all its losses from the inserted copy. The resulting degrees are $t$ on $S union H$ and $V-t$ on $T$, separately in each direction.

The vertices of $S$ consume $2(t-1)$ tour incidences at $T$. Only two remain; at least two must join $H$ to the rest. Hence no internal edge of $T$ can be used and $H$ must be traversed as one spanning path. Conversely both path ends have at least $t-h+1$ eligible neighbors in $T$, so choose distinct ones and close the path by alternating through all of $T$ and $S$.

To prove connectivity, delete fewer than $t$ vertices. If all of $S$ is lost, nothing else is lost. Some undesignated vertex of $T$ is joined to all of $H$, and each vertex of $T$ still has at least one neighbor there in each required direction, so the assertion holds. Otherwise the surviving $S,T$ form a connected core, strongly so for digraphs. Suppose the nonempty set $X$ of surviving vertices of $H$ unable to reach this core exists. All its external out-neighbors must be deleted. Let $d$ count the vertices of $T$ missing from the union of its out-neighborhoods. At least one such vertex exists, since fewer than $t$ vertices are deleted. Then $X$ lies among the in-neighbors in $H_0$ of a single vertex. Triangle-free support makes $X$ independent in $H$. Every $x in X$ has internal out-degree at least $d$, since it lost at least $d$ join arcs. Thus at least $d$ vertices of $H$ and $t-d$ of $T$ were deleted, a contradiction. Reverse all arcs for reachability from the core. The same argument with ordinary neighbors applies in undirected graphs. Deleting a minimum-degree vertex's neighbors gives the matching upper bound on connectivity.

*Conclusion of Theorem 1.* The completion changes no literal positions. Choose a constant $C_0$ so that the path construction fits at every order $h>=C_0 sqrt(L_w)$, including the cost of removing triangles. Take the largest such $w$. The ratio estimate in §5 gives
$ h^2/(4 C_0^2) < L_w <= h^2/C_0^2, quad epsilon V/2+1 <= h < epsilon V/2+3. $
Thus $L_w=Theta_epsilon(V^2)$ and $w=Theta(log V)$. Every projected input satisfies both promises, including those with no collision. Consequently the same one-gate substitution argument gives $36s>=L_w w^sigma$ even if the circuit is unrestricted outside the promise. This proves Theorem 1. #qed

In fact each path of $H$ gives precisely $D (t-2)! (t-1)!$ tours, where $D=t(t-1)$ in the directed model and $D=(t-1)^2-(t-2)$ in the undirected model. In the former the source has no lost incoming arc and the sink no lost outgoing arc. In the latter the two leaves have distinct forbidden neighbors in $T$, and we subtract the coincident choices. With the connectors fixed one orders the remaining vertices of $T$ and all of $S$ independently, fixing a direction through the labeled leaves to eliminate reversal.

For the paper proof one may also take $epsilon=(log V)^(-beta)$ with $0<2 beta<sigma$. Then $h=Theta(V (log V)^(-beta))$, the two degrees are $V/2 ± o(V)$, and the conditional lower bound becomes $Omega(V^2 (log V)^(sigma-2 beta))$. Neither assertion is an exact regularity claim.

== A balanced bipartite version with optimal connectivity

*Theorem 8.* At every sufficiently large even $V$, for fixed $0<epsilon<1/2$, put $t=floor((1/4-epsilon/12)V)$ and $r=V/2-2t+1$. The $Omega_epsilon(V^2 (log V)^sigma)$ bound under @ed holds for balanced bipartite $t$-connected graphs with exactly two prescribed degrees, $t$ and $t+r$.

_Proof._ Let $H$ be the disjoint union of a balanced path instance of order $2r-2$ and one isolated edge. Write $H_X,H_Y$ for its shores of size $r$. On each shore $i in {X,Y}$ add $S_i,T_i$ of sizes $t-1,t$. Join each $T_i$ completely to the opposite $S$ and opposite $H$. As in Theorem 7, designate one copy of each vertex of $H$ in the $T$ on its own shore, and for each edge of $H_0$ remove the two crossed joins and insert the copy edge. Finally insert a fixed perfect matching between the two $T$ sets avoiding every pair of designated vertices: since $2r<=t$ eventually, match designated vertices to undesignated ones on the other shore first. All edges respect the bipartition. Vertices outside the $T$ sets have degree $t$ and those inside have degree $t-1+r+1=t+r$.

The two $S$ sets together leave four tour incidences at the $T$ sets. Each of the two disjoint parts of $H$ needs at least two; hence both must be traversed as spanning paths and no edge between the $T$ sets is used. Conversely each of the paths has one end on each shore. Choose distinct connectors in each opposite $T$ for its two incident path ends. Join those connectors by a spanning alternating path through that $T$ and the opposite $S$. The two paths of $H$ and these two alternating paths close to a single tour.

Under fewer than $t$ deletions both $T$ sets survive, as does some edge of the fixed perfect matching. If both $S$ sets survive, the two complete bipartite cores therefore remain joined. If one $S$ set is entirely deleted, all $T$ vertices remain and the matching joins each vertex of the affected $T$ to the intact core. Every surviving vertex of $H$ reaches the core: otherwise a nonempty set unable to reach it lies on one shore or both. If it meets both, its join neighbors in the two $T$ sets number at least $2(t-r+1)>=t$. If on one shore, it is independent and the $d$ missing-neighbor argument of Theorem 7 applies. Thus connectivity is $t$. The input-bearing part has order $2r-2=Theta_epsilon(V)$, giving the bound by the same substitution. #qed

= An obstruction to regularizing the reduction

This section concerns the power of reductions, not the circuit complexity of Hamiltonicity on regular graphs. It is independent of the ED inequality. The graph-theoretic inputs are the almost-regular robust partition theorem of Kühn, Lo, Osthus and Staden (KLOS) \[6, Theorem 5.1\] and the Hamiltonicity theorem of Kühn, Osthus and Treglown as stated in \[6, Theorem 6.7\]. The argument is mathematical, not part of the Lean development.

*Theorem 9 (degree-spread obstruction).* Fix a real $C>=1$ and an integer $r>=1$. There are constants $gamma,delta,eta>0$ such that the following holds for all sufficiently large $w$. Let a map from lists to simple graphs of a fixed order $n<=C sqrt(L)$ have a Hamilton cycle in its output exactly when its input has a collision. Suppose that on each affine restriction of the input cube over $bb(F)_2$, every adjacency output not identically zero there is one on some subflat of relative codimension at most $r$. Then at most
$ 2^((1-delta)L) $
distinct lists give graphs in which, after disregarding at most $eta n$ exceptional vertices, the remaining degrees all lie in an interval of width $gamma n$. Degrees are measured in the original graph; in the directed case use one interval for all remaining in- and out-degrees together. Both the interval and the exceptional set may vary with the list. A “distinct list” means that its entries are pairwise distinct.

In particular the obstruction applies to exact regularity, without any density or connectivity hypothesis. A union of arbitrarily many affine flats of codimension at most $r$ as the one-set of an output suffices for the affine-restriction condition: intersect a contributing flat with the restriction. This includes signed literals, parities, and disjunctions of conjunctions of at most $r$ parity tests each. No bound on occurrences is needed. The result does not rule out general circuit preprocessing. In Theorem 7 the degree spread for fixed $epsilon$ is a positive fraction of the order; sending $epsilon$ to zero there loses the fixed square-root size constant.

== A counting bound for affine restrictions

*Sharp flat dimension.* A flat $z+U$ consisting only of distinct lists has codimension at least
$ D = sum_(t=1)^P ceil(log_2 t) = P w - P + 1. $
Indeed, for $t$ surviving rows let $H_i$ consist of vectors $v in bb(F)_2^b$ whose insertion in row $i$ alone belongs to the current direction space. The cosets $z_i+H_i$ are disjoint: if two intersected, adding both single-row variations would create a collision. At least one $H_i$ therefore has dimension at most $b-ceil(log_2 t)$. Project away that row. Every fiber is a coset of $H_i$ and the image flat still contains only distinct lists. Iterate and sum the lost dimensions. The displayed sum follows by grouping integers between successive powers of two.

Equality holds. Index the records by the leaves of a full binary tree of depth $w$. Give each internal vertex an independent bit. A record's first $w$ bits are the successive branch labels on its path, each XORed with the bit at the parent of that branch. At the first divergence the two records still differ. Each internal bit is recovered from any descendant record and its known leaf address. The remaining $w$ bits of each record are arbitrary, giving dimension $P-1+P w=L-D$. The full-cube flat bound and the single-row proof above were communicated independently during discussion of the obstruction.

Call an intersection of required-zero adjacency tests a _bucket_. A bucket containing only distinct lists has size at most
$ 2^((1-lambda)L), quad lambda= -log_2(1-2^(-r))/(4r)>0 $
for $w>=2$. Start on the full cube. On a surviving flat of codimension below $D$, at least one required-zero test is nonzero somewhere. Its one-set contains a subflat of relative codimension $s<=r$. Partition the current flat into the $2^s$ parallel translates and discard this subflat. If $s=0$ the branch ends. Otherwise at most a fraction $1-2^(-r)$ survives and dimension drops by at most $r$. Every contributing branch undergoes at least $ceil(D/r)$ such steps before its codimension reaches $D>=L/4$. Multiplying the surviving fractions proves the bound.

== Extracting a small set of tour arcs

Regard undirected edges as pairs of opposite arcs. Assign row and column labels in $[k]$ to each vertex, with label classes $L_i,R_i$, respectively. The type of $u -> v$ is the row label of $u$ followed by the column label of $v$. Call an arc good if these agree and bad otherwise. Put
$ I=1/2 sum_i abs(|L_i|-|R_i|), quad M=(k+1)(3k+1). $

*Lemma 10.* Given a cyclic tour of length strictly greater than $k I+k^3 M$ with these labels, one can cut it into paths (singletons allowed) retaining at most $k I+k^3 M$ arcs, all bad, so that the following directed multigraph is balanced and weakly connected on its nonisolated labels. Each path contributes one edge from the column label of its first vertex to the row label of its last vertex. 

_Proof._ Maximize the number of cuts subject to balance of the cut types and the stated connectivity, allowing an initial state with no cuts. With cuts present, the path multigraph is balanced precisely when the cut types are balanced: path starts are cut heads and path ends are cut tails. Any retained good arc could be cut, subdividing a multigraph edge through its common label (or giving a loop from the initial state). Thus all retained arcs are bad.

Call a retained type frequent if its multiplicity is at least $M$. Suppose the frequent types contain a simple directed cycle, of length at most $k$. We will add two cuts of each type on this cycle. Protect at most $k-1$ old segments whose edges span a tree of the nonisolated support. We allow a protected segment to be cut only in pairs preserving its connection.

For each cycle type occurring at least $k+1$ times in one segment, assign it to such a segment. On a segment with several assignments choose disjoint intervals, each bounded by two occurrences of its assigned type: take the earliest second occurrence among remaining types and discard the prefix through it after selecting its pair. Each other type loses at most one occurrence per step, so there are enough. Treat the initial uncut word, if necessary, as one linearly listed cyclic word of arcs. Every unassigned cycle type meets at least $3k+1$ segments, since each contributes at most $k$ occurrences. Choose two distinct segments for each such type avoiding the protected segments, all assigned segments and all previous single choices. Fewer than $3k+1$ are excluded: at most $k-1$ are protected and at most two per other cycle type were reserved.

The added cuts have balanced types. A consecutive selected pair of type $u -> v$ leaves a middle piece of label type $v -> u$. Ignoring direction, the pieces reconnect the old endpoints through both labels. Disjoint pairs concatenate this argument, including around the initially uncut word. A singly cut unprotected segment attaches both introduced labels to old endpoints, and the protected tree still connects all old labels. Thus connectivity persists, contradicting maximality.

Fewer than $k^2 M$ retained arcs have rare types. The total positive out-minus-in imbalance of retained types is $I$, since the cut types balance. Removing the rare arcs increases it by at most their number. The remaining acyclic multigraph decomposes into at most $I+k^2 M$ paths of length at most $k-1$: repeatedly follow edges from a source to a sink and remove one unit of flow. Restoring the rare arcs proves the bound, and in the stated range there must have been a cut. #qed

== Robust blocks and a sparse certificate

Write $H_2(p)=-p log_2 p-(1-p)log_2(1-p)$. Choose $0<alpha<1/6$ with $2C^2 H_2(3alpha)<lambda/2$, and put
$ K=ceil(8/alpha)+2, quad c=alpha/(4K). $
Choose $rho_0>0$ so that $2(K+1)rho_0<1/2$ and $2C^2 H_2(2(K+1)rho_0)<lambda/2$. Choose $tau>0$ sufficiently small relative to $c$ for \[6, Theorem 6.7\] with expansion range parameter $2tau$ and minimum semidegree fraction $c/2$, also $tau<c/4$. Apply \[6, Theorem 5.1\] with density $alpha/4$, range $tau$, and nondecreasing function
$ f(x)=min(rho_0,c x/(100 K^2)). $
Denote its order threshold and spread tolerance by $n_0,gamma_0$ and take
$ gamma=min(alpha,gamma_0/4), quad eta=min(alpha/2,gamma_0/4,rho_0,c/(100K n_0)). $

Fix a distinct input meeting the interval condition, with non-Hamiltonian graph $G$. Call the nonexceptional vertices normal and let $h$ be their number. Suppose first that the minimum original degree among normal vertices is at least $alpha n$ and $n$ is sufficiently large in terms of these constants. Form the undirected bipartite adjacency graph on $2h$ vertices, an edge from row copy $u$ to column copy $v$ for each arc $u -> v$ between normal vertices. Deletion of exceptional vertices reduces each normal degree by at most $eta n$. Thus its minimum degree is at least $alpha n/2>=(alpha/4)2h$ and the spread is at most $(gamma+eta)n<=gamma_0 2h$. We spell out the partition consequences because the two shores of a block will later be identified in an arbitrary order.

A robust neighborhood in a block $W$ consists of vertices with at least $nu |W|$ neighbors in the tested set. Ordinary robust expansion requires its size to exceed or equal the tested size plus $nu |W|$ for set sizes between $tau |W|$ and $(1-tau)|W|$. For a bipartite block with ordered partition $A,B$, test subsets of $A$ in the corresponding range relative to $|A|$, count only neighbors in $B$, and keep the threshold and additive gain relative to $|W|$. For directed out-expansion count vertices receiving the threshold number of arcs from the set.

KLOS provides $1/n_0<=rho<=nu<=tau$, $rho<=f(nu)$ and a partition into $k_0<=K-2$ blocks by (D6). By (D4) each vertex has at least $alpha n/(2K)$ neighbors in its own block; by (D5) in a supplied bipartite block at least $c n$ go across its supplied partition. Ordinary robust blocks cannot occur: test the larger natural shore, whose complement has at least $alpha n/(2K)$ vertices, and the robust neighborhood lies in the smaller shore. Nor can a supplied first shore $A$ mix natural shores. If it did, both natural portions of $B$ would occur by (D5), and then both portions of $A$ would have size at least $c n$. Test these two portions separately. Their robust neighborhoods in $B$ are disjoint, giving $|B|>=|A|+2nu |W|$, contrary to (C2), since $abs(|A|-|B|)<=2rho n$ and $rho<=c nu/(100 K^2)$. If $A$ is pure, (D5) forces $B$ pure as well.

Thus the normal blocks give row and column labels, with expansion in one of the two directions per block. Give every exceptional row a fresh label $s$ and every exceptional column a different fresh label $t$, making $k=k_0+2<=K$ labels. No arc type enters $s$ or leaves $t$. By (C2), $I<=k_0 rho n+eta n$. By (C3) there are at most $2 k_0 rho n^2$ present bad arcs between normal vertices: summing the external incidences bounded by $rho(2h)^2$ per block counts each such arc twice. There are at most $2eta n^2$ other present arcs, all bad.

*Lemma 11.* If a graph $G'$ on these vertices has a tour and every bad arc of $G'$ is present in $G$, then $G$ has a tour.

_Proof._ Apply Lemma 10 to the tour of $G'$. The retained arcs belong to $G$, and their number is at most
$ K^2 rho n + K eta n + K^3(K+1)(3K+1) <= c nu n/20 $
for sufficiently large $n$, uniformly since $nu>=1/n_0$. No balanced collection of cuts can meet an exceptional vertex: its outgoing arc has type starting at $s$ and its incoming arc has type ending at $t$. Thus every such arc is retained and no segment endpoint is exceptional. Each normal shore has size at least $c n$, so precisely the normal labels occur in the path multigraph. Its Euler tour links all paths in a cyclic order by virtual transitions from a row to a column of the same label.

Make these transitions actual one label at a time. For the current label cut all its virtual transitions. The resulting segments run from the available columns of that label to its available rows, giving a bijection between the two remaining shores of size $m>=c n/2$. Only endpoints occupied by retained arcs are unavailable on either shore: transitions already changed concern other labels. On the segments allow an arc if the end of the first can go in $G$ to the start of the second. Delete loops. This digraph has minimum semidegree at least $c n-c nu n/20-1>=c m/2$. It or its reverse is a robust $(nu/2,2tau)$-outexpander. Indeed each tested set of segment ends (starts in the reversed case) of size between $2tau m$ and $(1-2tau)m$ is within the original range on the corresponding shore, since at most $c nu n/20$ positions were lost. In the other shore deletion loses at most that many robust neighbors, and discarding loops reduces each neighbor count by at most one. Both the gain and the threshold therefore remain at least $nu m/2$.

By \[6, Theorem 6.7\] this auxiliary digraph has a Hamilton cycle (reverse it back if needed). Its order is sufficiently large uniformly by the positive lower bound on $nu$, using monotonicity of robust expansion. Reorder the segments accordingly, obtaining one cycle with all transitions of this label actual and the earlier ones intact. Iteration proves the assertion. #qed

== Finishing the obstruction

For the dense case record the two labelings and the set of present bad arcs. The associated bucket imposes zeros on all other bad positions. It contains the original list and only distinct lists, since a collision input there would contradict Lemma 11. In the sparse case the maximum original normal degree is at most $2alpha n$; including the exceptional rows there are at most $3alpha n^2$ arcs. Record all present arcs and require zero elsewhere, using monotonicity of Hamiltonicity. For bounded orders below the graph-theorem thresholds use the latter certificate with no size constraint, at constant cost.

For $p<=1/2$ there are at most $2^(H_2(p)n^2)$ subsets of at most $p n^2$ matrix positions, by the binomial bound (weight each subset under independent inclusion with probability $p$). Use $p=3alpha$ or $2(K+1)rho_0$ and at most $K^(2n)$ labelings (including the exceptional set). Since $n^2<=C^2 L$, the number of buckets is at most $2^(lambda L/2+O_K(n)+O(1))$. Their union has size at most $2^((1-lambda/2)L+o(L))$, so $delta=lambda/4$ suffices. More than half of the full cube consists of distinct lists, since the probability of a collision is at most $binom(P,2)2^(-b)<1/2$. Thus even after removing a small fixed fraction at either tail, the degree quantiles are separated by a linear gap on all but an exponentially small fraction of distinct lists. In the directed case discarding a degree value can require disregarding its whole vertex; discarding at most $floor(eta n/2)$ values at each tail still falls within the exception budget. #qed

== Adding arbitrary quadratic adjacency tests

*Corollary 12.* Assume the trilinear case over $bb(F)_2$ of the Chen–Ye rank comparison \[7\]. Theorem 9 still holds, with possibly smaller constants, if each adjacency output independently either satisfies the affine-restriction condition or is an arbitrary polynomial of degree at most two over $bb(F)_2$. This additional rank input is not used elsewhere in the paper.

_Proof._ It suffices to bound any bucket containing only distinct lists by $2^((1-lambda')L)$ for some constant $lambda'>0$, and then use $lambda'$ in the entropy choices above. Two facts about degree will be useful. The weight of a distinct list exceeds $L/32$ for large $w$: by the binomial bound, fewer than $P/2$ possible words have weight at most $w/8$, since $2 H_2(1/16)<1$. Also a nonzero Boolean polynomial function of degree $d$ is one at some point of weight at most $d$. Indeed in its multilinear representation each monomial coefficient is the sum modulo two of the values on subsets of its support.

First apply the subflat splitting argument to the affine-certificate tests only, stopping a branch when its codimension reaches $L/64$ or all such tests vanish identically there. The deep branches together have relative size at most $(1-2^(-r))^(L/(64r))$. The other terminal flats are disjoint. Fix such a flat $D$ of codimension $k<L/64$ with nonempty surviving bucket. Use affine coordinates on $D$ and collect the remaining required-zero quadratic tests into a vector $F$. Write $2^(-a)$ for the relative density of $F=0$ on $D$.

Consider the trilinear form
$ T(ell,x,y)=ell dot (F(x+y)+F(x)+F(y)+F(0)). $
For a trilinear form, analytic rank is minus the base-two logarithm of the bias $bb(E)(-1)^T$. Partition rank is the least number of terms, each a linear form in one argument times a bilinear form in the other two, summing to $T$. The rank input is that partition rank is at most $K_0$ times analytic rank for an absolute $K_0$. Let $chi(t)=(-1)^t$. With independent uniform arguments,
$ bb(E) chi(T) >= bb(E)_ell abs(bb(E)_x chi(ell dot F(x)))^2 >= 2^(-2a). $
For the first inequality write the square using $x$ and $x+y$. For fixed $ell,y$ the inner average of $chi(T)$ over $x$ is zero or one; multiplying by $chi(ell dot (F(y)+F(0)))$ cannot increase it. The second follows by Jensen and orthogonality in $ell$.

Thus $T$ has a decomposition of length $m<=2 K_0 a$. Kill the singleton linear factor of each term, imposing at most $m$ homogeneous equations on $ell$ and at most $m$ on the common space of $x,y$. This yields subspaces $Lambda,U$ with $T(Lambda,U,U)=0$. Choose a coset of $U$ of relative bucket density at least $2^(-a)$. On it every $ell dot F$ with $ell in Lambda$ is affine, since its quadratic polarization vanishes on $U$ and translation preserves polarization. Requiring all these functions to vanish costs at most $a$ more dimensions by the density bound. Complete a basis of $Lambda$ to a basis of the dual output space: at most $m$ quadratic tests remain.

The indicator of the resulting flat in the original cube is a product of at most $k+m+a$ affine factors. Multiply it by $1+Q$ for each remaining quadratic test $Q$, using the original ambient polynomials. The result is nonzero, is supported on the bucket and has degree at most $k+a+3m$. The two weight facts imply
$ L/32 < k + (1+6K_0)a, quad a > L/(64(1+6K_0)). $
Summing over the disjoint shallow flats and adding the deep-branch estimate gives the asserted exponential loss. The polarization and low-weight approaches were suggested in independent discussions. #qed

= References

+ Jiachen Ren. _Superlinear circuit lower bounds for graph three-colorability._ 2026. #link("https://arxiv.org/abs/2612.43459")[arXiv:2612.43459], especially §§2–6.
+ Daniel Weis. _The list-distinctness theorem behind $omega=9/4$ implies superlinear Boolean circuit lower bounds._ 2026. #link("https://github.com/danielweis/list-distinctness-circuits/blob/main/CircuitLowerBound.lean")[`CircuitLowerBound.lean`, theorem `cslib_lower_bound`]. The underlying list-volume result is external to this paper.
+ Olivier Togni. #link("https://dmtcs.episciences.org/414/pdf")[_Strong chromatic index of products of graphs._] Discrete Mathematics and Theoretical Computer Science 9 (2007), 47–56.
+ Bart M. P. Jansen and Astrid Pieterse. #link("https://doi.org/10.4230/LIPIcs.IPEC.2015.163")[_Sparsification upper and lower bounds for graph problems and not-all-equal SAT._] IPEC 2015, LIPIcs 43, §4.
+ Richard M. Karp. _Reducibility among combinatorial problems._ In Complexity of Computer Computations, Plenum, 1972, 85–103.
+ Daniela Kühn, Allan Lo, Deryk Osthus and Katherine Staden. _The robust component structure of dense regular graphs and applications._ #link("https://arxiv.org/abs/1401.0424v2")[arXiv:1401.0424v2], §§3, 5–6.
+ Qiyuan Chen and Ke Ye. _Partition rank and analytic rank over finite field._ 2026. #link("https://arxiv.org/abs/2611.30721")[arXiv:2611.30721].
+ OpenAI. _The matrix multiplication exponent is nine fourths._ OpenAI Math Release, 24 November 2026 edition, Theorem 2.2. Cited following \[1–2\].
