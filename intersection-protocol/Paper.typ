#set document(title: "Learning an intersection with O(log² d) bits, where d is the number of possible answers", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show table: set par(justify: false)
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 1): it => { counter(math.equation).update(0); it }
#set math.equation(supplement: none)
#set math.equation(numbering: n => { let h = counter(heading).get().first(); "(" + str(h) + "." + str(n) + ")" })

#let Dcc = math.op("D")
#let NA = $N^"A"$
#let NB = $N^"B"$
#let sil = math.op("sil")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Learning an intersection with $O(log^2 d)$ bits, \ where $d$ is the number of possible answers]

Daniel Berlin \
22 December 2026]

*Abstract.* Alice holds a set $x$ from a finite family $X$ and Bob a set $y$ from a finite family $Y$. Both must learn $x inter y$. Let $d$ count the distinct intersections on $X times Y$ and $b = ceil(log_2 d)$. We give a deterministic protocol using at most $30 b^2 + 6$ bits, independent of the ground set and the sizes of the families. Each phase costs at most $5 b$ bits and reduces the number of possible answers by a factor of at least $8\/7$. Known results give $O(b^3)$ bits. Encoding a partition into $chi$ monochromatic rectangles as an intersection problem recovers the classical $O(log^2 chi)$ bound of Aho, Ullman and Yannakakis with a worse constant; the separation of Ambainis, Kokainis and Kothari shows that the exponent $2$ cannot be lowered.

A promise on the pair of inputs changes the problem. Suppose the intersection belongs to a public list of $d$ patterns. On the full cubes, deciding a prescribed nonconstant colour costs between $B log(3\/2)$ and $O(B log^2 d)$ bits for a sunflower-type packing number $B$. We show $B = O(R + 1)$ for randomized complexity $R$, and $B = O(log^2 (2 + r))$ for $[0,1]$-valued rank-$r$ approximations with error $1\/3$ on the promise.

On the $k$-layers of $[n]$, with $g = n - 2k >= 0$, we give an _exact recovery_ protocol using $O(h^2 log^2 (2d))$ bits if each coordinate occurs in at most $h >= 1$ patterns and each nonempty pattern has size at least $g$. For _colour_ we allow all sizes and all such gaps. With $q$ one more than the packing number subject to two layer size constraints, $O(h^2 q^2 log^2 (2d))$ bits suffice even if the frequency bound holds only for patterns larger than $g\/(2q)$. Fractional covers of bounded weight by blocks of bounded coordinate frequency give $O(q log^2 (2d))$ bits.

Without any frequency bound, put $b_d=log(2d)$ and $e_p=log(2+p)$, where $p$ counts the distinct nonempty sets of patterns containing a point. We obtain $O(rho q b_d^2+e_p)$ bits for colour when the positive values of $g+|S|$ for listed patterns $S$ are within a factor $rho$. For arbitrary sizes we locate $g+|x inter y|$ within a factor four, distinguishing zero, in $O(b_d^3+e_p)$ bits. One choice of a sample row controls both players' private means at every scale. This gives $O((q+b_d)b_d^2+e_p)$ bits for colour. On the full layers $q=O(min(1+R,log^2(2+r)))$ with the same error and range requirements as on the cubes. The full-product theorem and parts of the promise arguments are formalized in Lean 4 with Mathlib (Section 16).#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/intersection-protocol")]

= Results

Let $Omega$ be a set (of any size) and let $X, Y$ be finite families of finite subsets of $Omega$. Alice receives $x in X$ and Bob receives $y in Y$; every pair in $X times Y$ is a possible input. They communicate by a deterministic protocol, and at the end both must know $x inter y$. Put
$ P = P(X, Y) = {x inter y : x in X, y in Y}, quad d = |P|, quad b = ceil(log_2 d) $
(with $b = 0$ for $d <= 1$). The members of $P$ are the _possible answers_; they are sets, and $d$ counts distinct sets, not their sizes. Write $Dcc(X, Y)$ for the least depth of a protocol tree solving the task (Section 2). Logarithms are to base two.

*Theorem 1.* $b <= Dcc(X, Y) <= 30 b^2 + 6$.

The lower bound holds because the leaves of a protocol tree must carry at least $d$ distinct labels. The theorem concerns the full product $X times Y$; Section 4 shows that it fails badly under a promise on the joint inputs, and Section 5 determines, up to a factor $log^2 d$, the complexity of a decision version in which the intersection is promised to lie in a list of $d$ coloured patterns (Theorem 5).

Section 7 returns to recovering the intersection itself. If the inputs have equal size $k$ and the list has bounded coordinate frequency, Theorem 7 gives a sufficient condition for recovery with no dependence on the largest pattern size. In particular, empty and the singletons, the hard example on full cubes, admit $O(log^2 (2d))$ bits on the middle layer.

Sections 8–10 ask how much of the intersection the players need to recover to decide its colour on equal layers. Theorem 8 gives a stopping rule: once they know a sufficiently large common subset, they can finish without naming the intersection. Theorems 9 and 10 use approximate covers and bounded frequency, respectively. For patterns made up of at most $w$ incidence types, Theorem 11 gives a bound linear in the layer packing parameter for fixed $w$. Theorem 12 allows overlapping blocks and an exact fractional cover in place of a decomposition into types.

Section 11 improves Theorem 12 by separating the search for a scale from the recovery of blocks. A weighted test locates two adjacent thresholds even though its answers need not be monotone. One final selection then suffices to reach the stopping rule (Theorem 13). Section 12 takes a different route: it suffices to separate pairs of opposite colours whose differences are large relative to their common part and the gap (Theorem 14). When the positive sizes $g+|S|$ lie in a narrow window, the cost depends only logarithmically on the total number of incidence types, with no bound on the number in a single pattern (Theorem 15).

Section 13 replaces separation by a bound on how many disjoint petals can account for the same reported position (Theorem 16). A monotone formula selects a comparison at a cost logarithmic in the number of choices, making the logarithm of the number of types an additive term in the window bound (Theorem 17). Section 14 removes the window hypothesis. One comparison estimates the weight of the intersection at many thresholds simultaneously. The players select a common row of samples for all possible stages in advance (Lemmas 17 and 18), so the cost of naming types does not multiply by the number of stages. They bracket the augmented size (Theorem 18), then run one window protocol (Theorem 19). Theorem 20 gives a conditional improvement if a single cut in the comparison word can be found cheaply.

_What is new._ A polylogarithmic bound $Dcc(X, Y) = O(log^3 d)$ already follows from known results: Möbius inversion over the poset $P$ shows that every predicate "$x inter y$ lies in an up-set of $P$" has a matrix whose complement has rank at most $d$ and whose ones are covered by at most $d$ rectangles, the rank–cover bound of Lovász and Saks then gives $O(log^2 d)$ bits per predicate, and binary search over a linear extension of $P$ needs $ceil(log d)$ predicates (Proposition 4 in Section 6). The new part of Theorem 1 is the exponent $2$, which is optimal (Proposition 3), and an explicit constant.

_Why the number of answers._ For a general function $F : X times Y -> Z$ no bound in terms of $|Z|$ is possible (equality on $n$ bits has two values and needs $n + 1$ bits). For intersections the only obvious parameters are the size of the ground set, the sizes of the sets, and $|X|, |Y|$, and all of them can be much larger than the number of answers: for instance, if $X$ consists of arbitrary sets all containing a fixed set $A$ and $Y = {A}$, then $d = 1$. Theorem 1 says that, up to squaring, $log d$ is the complexity, whatever the other parameters.

*Corollary 2 (partitions).* Let $F : X times Y -> Z$ be any function whose matrix is partitioned into $chi$ rectangles on each of which $F$ is constant. Then $Dcc(F) <= 30 ceil(log chi)^2 + 6$.

_Proof._ Number the rectangles $R_i = A_i times B_i$, $i = 1, dots, chi$, let the ground set be ${1, dots, chi}$ and map $x |-> hat(x) = {i : x in A_i}$, $y |-> hat(y) = {i : y in B_i}$. Then $hat(x) inter hat(y) = {i : (x, y) in R_i}$ is the singleton of the rectangle containing $(x, y)$, so the encoded families have at most $chi$ possible answers (exactly $chi$ if no rectangle is empty), and learning the answer determines $F(x, y)$. Each player computes his encoding locally. $square$

Corollary 2 recovers, with a worse constant, the classical bound $Dcc(F) = O(log^2 chi(F))$ of Aho, Ullman and Yannakakis \[1\] in terms of the partition number $chi(F)$ (see Section 6). Conversely, the same encoding turns every function into an intersection problem with $d = chi(F)$ whose complexity is at least $Dcc(F)$, so the separations of Section 6 imply:

*Proposition 3 (the square is needed).* For every $epsilon > 0$ there are families $X, Y$ with arbitrarily large $d$ and $Dcc(X, Y) >= (log d)^(2 - epsilon)$. In particular no bound $Dcc(X, Y) <= C b^(2 - epsilon) + C'$ holds for all families.

_Proof._ Ambainis, Kokainis and Kothari \[3\] give Boolean functions $F_n$ with $chi(F_n) -> infinity$ and $Dcc(F_n) >= (log chi(F_n))^(2 - o(1))$. Encode a minimum partition of $F_n$ as in the proof of Corollary 2; no rectangle of a minimum partition is empty, so the encoded families have $d = chi(F_n)$ possible answers. A protocol learning $hat(x) inter hat(y)$ computes $F_n$, so $Dcc(hat(X), hat(Y)) >= Dcc(F_n) >= (log d)^(2 - o(1))$, and this is at least $(log d)^(2 - epsilon)$ for all large $n$. If a bound $C b^(2 - epsilon) + C'$ held for all families, the instances for $epsilon \/ 2$ would give $(log d)^(2 - epsilon \/ 2) <= C ceil(log d)^(2 - epsilon) + C'$ for arbitrarily large $d$, which is false. $square$

Thus Theorem 1 is optimal up to the constant and the $o(1)$ in the exponent, for the class of all families; for particular classes (Section 6) it may be far from optimal.

= The model

A _protocol tree_ is a finite rooted binary tree whose internal nodes belong to Alice or to Bob and carry a function of the owner's input with values in ${0, 1}$; leaves carry an output set. On inputs $(x, y)$ the players follow the path chosen by these functions; both know the path, hence the label of the leaf. The tree _solves_ $X times Y$ if the leaf reached on $(x, y)$ is labelled $x inter y$ for all $x in X$, $y in Y$; its cost is its depth. For the proofs we use an inductive notion. A rectangle $X times Y$ is _solvable with $c$ bits_ if either $|P(X, Y)| <= 1$, or $c >= 1$ and one player can cover his family by two families each of which is solvable with $c - 1$ bits against the other player's family: $X subset.eq X_1 union X_2$ with $X_1 times Y$ and $X_2 times Y$ solvable with $c - 1$ bits, or symmetrically for $Y$.

*Lemma 1.* (a) $X times Y$ is solvable with $c$ bits if and only if some protocol tree of depth at most $c$ solves it; hence $Dcc(X, Y)$ is the least such $c$. (b) Solvability is preserved under passing to subfamilies $X' subset.eq X$, $Y' subset.eq Y$, under increasing $c$, and under exchanging the roles of the players. (c) If $X times Y$ is solvable with $c$ bits then $|P(X, Y)| <= 2^c$.

_Proof._ (a) From a solvable rectangle build a tree by induction: if $|P| <= 1$ a leaf labelled by the only possible answer (any label if $P$ is empty); if Alice covers $X$ by $X_1, X_2$, she sends $0$ when $x in X_1$ and $1$ otherwise, and the players continue with the trees for $X_1 times Y$ or $X_2 times Y$ (an $x in X without X_1$ lies in $X_2$). Conversely, at the root of a tree of depth at most $c$ owned by Alice with function $f$, the families $X_j = {x in X : f(x) = j}$ cover $X$ and are solved by the two subtrees, of depth at most $c - 1$; at a leaf labelled $o$, every possible answer equals $o$. (b) Induction on the definition; for exchanging the players note $P(Y, X) = P(X, Y)$. (c) Induction: $P(X, Y) subset.eq P(X_1, Y) union P(X_2, Y)$ when $X subset.eq X_1 union X_2$. $square$

*Lemma 2 (multi-way messages).* Let $M$ be a finite set with $|M| <= 2^t$ and let $(X_m)_(m in M)$ be families covering $X$ such that every $X_m times Y$ is solvable with $c$ bits. Then $X times Y$ is solvable with $c + t$ bits. The same holds for covers of $Y$.

_Proof._ Induction on $t$. For $t = 0$, $M$ is empty (then $X$ is empty and $P = emptyset$) or a singleton (then $X subset.eq X_m$ and Lemma 1(b) applies). For $t >= 1$ with $|M| <= 2^(t - 1)$, the induction hypothesis gives $c + t - 1$ bits, and Lemma 1(b) allows $c + t$. For $t >= 1$ with $|M| > 2^(t - 1)$, split $M$ into a part $M_1$ of size $2^(t - 1)$ and its complement, of size at most $2^(t - 1)$; Alice covers $X$ by the unions over the two parts, each solvable with $c + t - 1$ bits by induction. For covers of $Y$ exchange the players (Lemma 1(b)). $square$

In words, a player may send the name of one of at most $2^t$ messages with $t$ bits, choosing any message whose family contains his input.

*Lemma 3 (the answer and the trivial protocol).* (a) For $x in X$, $y in Y$, the set $x inter y$ is the largest member of $P$ contained in both $x$ and $y$. (b) $X times Y$ is solvable with $2 d$ bits.

_Proof._ (a) $x inter y in P$, and every $S subset.eq x$, $S subset.eq y$ satisfies $S subset.eq x inter y$. (b) Alice announces $tau(x) = {S in P : S subset.eq x}$ and Bob announces $tau(y)$, each a subset of $P$ ($d$ bits each by Lemma 2). If $tau(x) = tau(x')$ and $tau(y) = tau(y')$ then $x inter y in P$ is contained in $x'$ and in $y'$, so $x inter y subset.eq x' inter y'$, and symmetrically; so each final rectangle has at most one possible answer. $square$

= The protocol

The protocol runs in phases. Fix $B = b$, computed from the initial families, once and for all; then $d <= 2^B$ holds at every later rectangle, since the set of possible answers only shrinks. A phase starts at a rectangle $X times Y$ (the one determined by the transcript so far); within the phase $P = P(X, Y)$ and $d = |P|$ are frozen. If $d <= 3$ the players finish with the trivial protocol of Lemma 3 ($2 d <= 6$ bits). Otherwise $d >= 4$, and the phase leads, after at most $5 B$ bits, to rectangles with at most $7 d \/ 8$ possible answers. For $U in P$ write $P_(<= U) = {T in P : T subset.eq U}$.

== Many subsets

*Lemma 4.* Suppose $d >= 3$ and some $U in P$ satisfies $2 |P_(<= U)| >= d$. If Alice announces $x inter U$ and Bob announces $y inter U$, each player sends at most $B$ bits, and every resulting rectangle has at most $d - |P_(<= U)| + 1 <= 7d\/8$ possible answers (at most $3d\/4$ when $d >= 4$).

_Proof._ Fix $x_0 in X$, $y_0 in Y$ with $x_0 inter y_0 = U$. For $x in X$, $x inter U = (x inter y_0) inter U$, and $x inter y_0 in P$. So Alice's traces lie in ${S inter U : S in P}$, a set of at most $d <= 2^B$ elements, and by Lemma 2 she can name her trace with $B$ bits; the same holds for Bob, using $x_0 inter y$. (The trace itself need not belong to $P$.) In the rectangle of inputs with traces $tau, sigma$, every possible answer $T = x inter y$ with $T subset.eq U$ equals $T inter U = (x inter U) inter (y inter U) = tau inter sigma$. So at most one member of $P_(<= U)$ survives, and the rectangle has at most $d - |P_(<= U)| + 1 <= d - d\/2 + 1$ possible answers; this is at most $7d\/8$ for $d >= 3$, and at most $3d\/4$ for $d >= 4$. $square$

== Few subsets: silent stages

Suppose now that $2|P_(<= U)| < d$ for every $U in P$. For a box $Z = X' times Y'$ and a set $S$ put
$ NA_Z (S) = P({x in X' : S subset.eq x}, Y'), quad NB_Z (S) = P(X', {y in Y' : S subset.eq y}), $
the answers of $Z$ produced by a pair whose Alice (resp. Bob) component contains $S$. Call $S in P$ _light for Alice on $Z$_ if $8|NA_Z (S)| <= 7d$, and similarly for Bob. The silent parts are
$ sil_A (Z) = {x in X' : "no" S in P "with" S subset.eq x "is light for Alice on" Z}, $
and $sil_B (Z)$ likewise, and the next box is $Z' = sil_A (Z) times sil_B (Z)$. Put $Z_0 = X times Y$ and $Z_(j + 1) = Z_j '$.

A _stage_ on the box $Z_j$ goes as follows. Alice sends $0$ if $x in sil_A (Z_j)$; otherwise she sends $1$ followed by the name ($B$ bits) of some $S in P$ light for Alice on $Z_j$ with $S subset.eq x$, and the phase ends. If Alice sent $0$, Bob does the same with his test, which also refers to the box $Z_j$ before the stage (not to the box after Alice's bit). If both sent $0$, the next stage starts on $Z_(j + 1)$. When a player names $S$, the answer lies in $NA_(Z_j)(S)$ (resp. $NB_(Z_j)(S)$), since the remaining Alice inputs all contain $S$ and lie in the first family of $Z_j$; so the rectangle reached has at most $7 d \/ 8$ possible answers.

*Lemma 5 (cost of the stages).* If $Z_m$ has no possible answer (one of its families is empty), and every rectangle with at most $7d\/8$ possible answers is solvable with $c$ bits, then $Z_0$ is solvable with $c + B + 2m$ bits. The same holds starting from any box $Z$ in place of $Z_0$.

_Proof._ Induction on $m$; for $m = 0$ the box has no possible answer. For the step, Alice covers $X'$ by $sil_A (Z)$ and its complement, the complement is covered by the families ${x in X' : S subset.eq x}$, $S$ light for Alice (at most $d <= 2^B$ of them), each solvable with $c$ bits, so the complement is solvable with $c + B$ bits by Lemma 2. On $sil_A (Z) times Y'$ Bob does the same (his light families are solvable against $sil_A (Z) subset.eq X'$ by Lemma 1(b)); his silent part leads to $Z'$, solvable with $c + B + 2(m - 1)$ bits by induction. So the stage adds two bits. $square$

*Lemma 6 (crossed witnesses).* Let $S$ be a possible answer of $Z_(j + 1)$ and $Z = Z_j$. Then $I = NA_Z (S) inter NB_Z (S)$ has $4 |I| >= 3 d + 1$ elements, and for every $T in I$ some possible answer $W$ of $Z$ contains $S union T$.

_Proof._ Let $S = x inter y$ with $x in sil_A (Z)$, $y in sil_B (Z)$. Since $Z subset.eq X times Y$, $S in P$, and $S subset.eq x$, $S subset.eq y$; by silence $S$ is light for neither player, so $8|NA_Z (S)| > 7 d$ and $8 |NB_Z (S)| > 7 d$. Both sets lie in $P$, which has $d$ elements, so $|I| >= |NA_Z (S)| + |NB_Z (S)| - d > 7d\/4 - d = 3d\/4$. For $T in I$ choose $(x', y')$ in $Z$ with $S subset.eq x'$ and $x' inter y' = T$, and $(x'', y'')$ in $Z$ with $S subset.eq y''$ and $x'' inter y'' = T$. The crossed pair $(x', y'')$ lies in the box $Z$ (here we use that $Z$ is a product), and $W = x' inter y''$ contains $S$ and $T$. $square$

The two witnesses need not coincide, and $S union T$ need not be a possible answer. This is where the full product is used.

*Lemma 7 (counting).* For a set $S$ and $j >= 0$ put
$ V_j (S) = sum_(U in P, med S subset.eq U) |P_(<= U)|^j. $
(a) For every possible answer $S$ of $Z_j$, $(3 d + 1)^j <= 4^j V_j (S)$.
(b) If $2|P_(<= U)| < d$ for all $U in P$, then $2^j V_j (S) <= d (d - 1)^j$ for every $S$.
(c) In the few-subsets case, $Z_(2B)$ has no possible answer.

_Proof._ (a) Induction on $j$. For $j = 0$, $V_0 (S) = |{U in P : S subset.eq U}| >= 1$ since $S in P$. For the step let $S$ be an answer of $Z_(j + 1)$ and $I$, $W = W_T$ as in Lemma 6; by induction $(3d + 1)^j <= 4^j V_j (W_T)$. For each $T in I$ every $U in P$ with $W_T subset.eq U$ contains $S$ and $T$, so
$ sum_(T in I) V_j (W_T) <= sum_(T in I) sum_(U in P, med S subset.eq U, med T subset.eq U) |P_(<= U)|^j = sum_(U in P, med S subset.eq U) |{T in I : T subset.eq U}| dot |P_(<= U)|^j <= V_(j + 1)(S), $
because $I subset.eq P$. Hence $(3 d + 1)^(j + 1) <= 4 |I| (3d + 1)^j <= 4 dot 4^j sum_(T in I) V_j (W_T) <= 4^(j + 1) V_(j + 1)(S)$.
(b) Each term satisfies $2^j |P_(<= U)|^j <= (d - 1)^j$, and there are at most $d$ terms.
(c) Suppose $S$ is a possible answer of $Z_k$, $k = 2B$; here $B >= 2$ since $4 <= d <= 2^B$, but $B >= 1$ suffices for the argument. By (a), (b) and $d <= 2^B$,
$ (3 d + 1)^(2B) <= 4^(2B) V_(2B)(S) <= 2^(2B) d (d - 1)^(2B) <= 2^(3B) (d - 1)^(2B) = (8 (d - 1)^2)^B, $
while $(8 (d - 1)^2)^B < ((3d + 1)^2)^B = (3d + 1)^(2B)$: a contradiction, since $8 (d - 1)^2 < (3 d + 1)^2$. $square$

_Intuition (not used in the proofs)._ Unwinding the induction, $V_j (S)$ is an upper bound for the number of $j$-tuples $(T_1, dots, T_j)$ obtained by choosing a partner $T$ (Lemma 6) at each step back from $S$: there are more than $(3d\/4)^j$ of them, each lying below one initial $U$, which leaves room for at most $d (d\/2)^j$. The count is a proof that the silent stages end; it is not a probabilistic argument.

== A phase and the proof of Theorem 1

*Lemma 8 (a phase).* Suppose $4 <= d <= 2^B$ and every rectangle with at most $7d\/8$ possible answers is solvable with $c$ bits. Then $X times Y$ is solvable with $c + 5 B$ bits.

_Proof._ In the many-subsets case Lemma 4 and Lemma 2 give $c + 2B$ bits. Otherwise Lemma 7(c) shows that $Z_(2B)$ has no possible answer, and Lemma 5 with $m = 2B$ gives $c + B + 4 B$ bits. $square$

_Proof of Theorem 1._ The lower bound is Lemma 1(c). For the upper bound we show by induction on $r$: if $d <= 2^B$ and $d dot 7^r < 4 dot 8^r$, then $X times Y$ is solvable with $5 B r + 6$ bits. If $d <= 3$, Lemma 3 gives $2 d <= 6$ bits; this covers $r = 0$. Otherwise apply Lemma 8 with $c = 5 B (r - 1) + 6$: a rectangle with $d'$ answers and $8 d' <= 7 d$ has $d' <= 2^B$ and $8 d' 7^(r - 1) <= d 7^r < 4 dot 8^r$, so it is solvable with $c$ bits by induction. Finally take $B = b$ and $r = 6 b$: $d dot 7^(6b) <= (2 dot 7^6)^b <= (8^6)^b < 4 dot 8^(6b)$, because $2 dot 7^6 = 235298 <= 262144 = 8^6$. The cost is $5 b dot 6 b + 6 = 30 b^2 + 6$. $square$

In words: each phase costs at most $5b$ bits and multiplies the number of possible answers by at most $7\/8$; since $(7\/8)^6 < 1\/2$, at most $6 b$ phases are needed, after which at most $6$ bits finish.

The protocol is explicit, but the players compute sets of possible answers of sub-rectangles, which takes time polynomial in $|X|$, $|Y|$ and the size of the sets, not in $b$.

= Remarks

_The promise version fails._ Let $X = Y$ be all subsets of an $n$-element ground set and allow only pairs with $|x inter y| <= 1$. The possible answers are $emptyset$ and the $n$ singletons, so $d = n + 1$; but a protocol learning $x inter y$ on the allowed pairs decides whether $x inter y = emptyset$, that is, unique disjointness, which needs $Omega(n)$ bits even for randomized protocols (Razborov \[8\]; his hard distribution is supported on pairs meeting in at most one element). Where the proof uses the product: in Lemma 6 the crossed pair $(x', y'')$ must be a legal input, and in Lemma 4 Alice's trace is computed through the pair $(x, y_0)$. Section 5 explains the example by a packing number, which equals $n$ here.

_Many parties._ The same argument extends, with the same three ingredients (traces on a large answer, silent stages with tests on the pre-stage box, and the count of Lemma 7 with threshold $1 - 1\/(4p)$), to $p$ parties writing on a blackboard and learning $x_1 inter dots.c inter x_p$ over a product of $p$ families, with cost at most $3 p (2p + 1) b^2 + 3p$. We do not give the proof here; it is not formalized.

= A promise version with coloured patterns

Section 4 shows that a promise on the joint inputs can destroy Theorem 1. In this section we study one kind of promise in detail, for a decision problem. The ground set is $[n] = {1, dots, n}$, and each player may hold an arbitrary subset of it. A public list $P$ of $d >= 1$ distinct subsets of $[n]$, the _patterns_, is given together with a colouring $c : P -> {0, 1}$. Alice holds $x subset.eq [n]$, Bob holds $y subset.eq [n]$, it is promised that $x inter y in P$, and both players must output $c(x inter y)$; nothing is required on the other pairs. Write $Dcc(P, c)$ for the least depth of a protocol tree whose leaves carry an output bit and which outputs $c(x inter y)$ on every promised pair, and $R(P, c)$ for the least worst-case cost of a public-coin randomized protocol that outputs $c(x inter y)$ with probability at least $2\/3$ on every promised pair (for $R$ it suffices that one player outputs). If $c$ is constant no communication is needed, so we assume that $c$ is not constant; then $d >= 2$. The example of Section 4 is the case $P = {emptyset, {1}, dots, {n}}$ with $c(emptyset) = 0$ and $c({i}) = 1$: there $d = n + 1$ and $Omega(n)$ bits are needed. The quantity that governs the complexity is the following packing number.

*Definition.* Let $T subset.eq [n]$ (the _core_; $T$ need not belong to $P$) and $b >= 1$. A _witness of size $b$ with core $T$_ is a sequence $A_1, dots, A_(2b)$ of members of $P$, $b$ of each colour, such that $T subset.eq A_i$ for every $i$ and the _petals_ $A_i without T$ are pairwise disjoint: $(A_i without T) inter (A_j without T) = emptyset$ for $i != j$. The _packing number_ $B = B(P, c)$ is the largest $b$ for which a witness of size $b$ exists, and $0$ if there is none.

A witness is a sequence, not a set. Since a nonempty set is not disjoint from itself, the only pattern that can occur more than once in a witness is $T$ itself (when $T in P$), whose petal is empty; it may then be used as often as needed, always with the colour $c(T)$. If $A_1, dots, A_(2b)$ is a witness with core $T$, it is also a witness with core $A_1 inter dots.c inter A_(2b) supset.eq T$, since the petals only shrink; so the cores may be restricted to intersections of nonempty subfamilies of $P$, and $B$ depends only on $(P, c)$, not on $n$. Two patterns $A, A'$ of different colours form a witness of size $1$ with core $A inter A'$, so $B >= 1$. At most one colour can use the repeated empty petal, so $B <= d - 1$.

_Example (repeated empty petals are needed)._ For $P = {emptyset, {1}, dots, {n}}$ coloured as above, the sequence consisting of $n$ copies of $emptyset$ and the $n$ singletons is a witness of size $n$ with core $emptyset$, and $B = n$. If each pattern could be used at most once, the largest size would be $1$ for this family, and Theorem 5(a) below with this quantity in place of $B$ would give $O(log^2 n)$ bits for unique disjointness, which is false (Razborov \[8\]; also Theorem 5(b)).

*Theorem 5.* Let $c$ be not constant. Logarithms are to base two and $ln$ is the natural logarithm. \
(a) $Dcc(P, c) <= (8 (B + 1) ln(d\/2) + 1)(2 ceil(log d) + 3)$. \
(b) $Dcc(P, c) >= B log(3\/2)$. \
(c) $B <= 450 ln 2 dot (R(P, c) + 1)$. \
(d) Let $M$ be a real matrix with rows and columns indexed by the subsets of $[n]$, with all entries in $[0, 1]$ and rank $r$, such that $|M(x, y) - c(x inter y)| <= 1\/3$ whenever $x inter y in P$. Then $B <= 216 m^2 + 72$, where $m = 2 ceil(log(2 + r)) + 5$.

The matrix in (d) is arbitrary off the promise, and on the promise it need not be a function of $x inter y$. Combining the parts:

*Corollary 6.* If $c$ is not constant, then $B log(3\/2) <= Dcc(P, c) = O(B log^2 d)$, and
$ Dcc(P, c) = O(min{R(P, c) + 1, log^2(2 + r)} dot log^2 d), $
where $r$ is the least rank of a matrix $M$ as in Theorem 5(d).

Nothing here depends on $n$ or on the sizes of the patterns. The entries of $M$ must be bounded: the matrix $(|x inter y|)_(x, y)$ has rank at most $n$ and equals the colour on every promised pair of the example above, where $B = n$. The protocol of part (a) is correct on every promised pair even if the players' inputs are restricted to arbitrary subfamilies of subsets of $[n]$ (with $B$ still computed from $(P, c)$), since it never uses that a particular input is possible; parts (b) to (d) use that all subsets are possible inputs, through Lemma 11 below. The layer protocol of Section 7 does not require that embedding.

== The protocol

The players maintain a public _pool_ $Q subset.eq P$ that contains $x inter y$ whenever the input is promised; initially $Q = P$. If all members of $Q$ have the same colour, both output it (and output $0$ if $Q$ is empty); this costs nothing. Otherwise they run a _phase_. Let $a_0, a_1 >= 1$ be the numbers of members of $Q$ of colour $0$ and $1$, and call $Phi(Q) = a_0 a_1$ the _potential_ of $Q$. During the phase the _weights_ $w(A) = 1\/(2 a_(c(A)))$, $A in Q$, are frozen; each colour has weight $1\/2$, and $w(cal(F))$ denotes the total weight of a family $cal(F) subset.eq Q$. For a coordinate $e in [n]$ let $w(e)$ be the weight of the members of $Q$ containing $e$. Put $q = B + 1$ and $alpha = 1\/(4 q)$. A player names a member of a public list of at most $d$ items with $ceil(log d)$ bits.

*Lemma 9 (potential).* If a phase replaces $Q$ by $Q' subset.eq Q$ with $w(Q without Q') >= alpha$, then $Phi(Q') <= (1 - alpha) Phi(Q)$.

_Proof._ Let $f_j$ be the fraction of the members of colour $j$ that survive, and $u = 1 - f_0$, $v = 1 - f_1$, both in $[0, 1]$. Then $w(Q without Q') = (u + v)\/2$, and $Phi(Q')\/Phi(Q) = (1 - u)(1 - v) = 1 - u - v + u v <= 1 - (u + v)\/2$, since $u v <= min(u, v) <= (u + v)\/2$. $square$

A phase consists of the following steps.

_Step 1 (frequent coordinates)._ Let $T = {e in [n] : w(e) > 1 - alpha}$. For every $A in Q$ with $T subset.eq.not A$ fix a representative $r(A) in T without A$, and let $cal(R)$ be the set of representatives, $|cal(R)| <= d$. Alice says whether $cal(R) subset.eq x$, and if not, she names an element $e in cal(R) without x$; otherwise Bob says whether $cal(R) subset.eq y$, and if not, he names an element $e in cal(R) without y$. If an element $e$ was named, then $e in.not x inter y$, the new pool is ${A in Q : e in.not A}$, of weight less than $alpha$ because $w(e) > 1 - alpha$, and the phase ends. Otherwise $cal(R) subset.eq x inter y$, so every $A in Q$ with $T subset.eq.not A$ misses the element $r(A)$ of $x inter y$ and is not the answer; the new pool is $Q_1 = {A in Q : T subset.eq A}$, and if $w(Q without Q_1) >= alpha$ the phase ends. (The set $T$ may be large; only the at most $d$ representatives are tested.)

_Step 2 (heavy patterns)._ The weights are still those of the start of the phase. For $S in Q_1$ let $N(S) = {A in Q_1 : (A without T) inter (S without T) != emptyset}$, and call $S$ _heavy_ if $w(N(S)) >= alpha$ and _light_ otherwise. Alice says whether $x$ contains a heavy $S$. If so, she names the first such $S$ in a fixed order, and Bob names $tau = y inter S$ in the public list ${A inter S : A in Q_1}$ (if $y inter S$ is not in the list, the input is not promised, and Bob names the first item). If $x inter y = A in Q_1$ then $y inter S = (x inter y) inter S = A inter S$, because $S subset.eq x$; so the new pool ${A in Q_1 : A inter S = tau}$ contains $x inter y$. If $tau = T$, every member of $N(S)$ is removed, and the weight lost is at least $w(N(S)) >= alpha$. If $tau != T$, choose $e in tau without T$ (note $T subset.eq tau$); every surviving pattern contains $e$, and $w(e) <= 1 - alpha$ because $e in.not T$, so again the weight lost is at least $alpha$. The phase ends. If $x$ contains no heavy pattern, then under the promise $x inter y subset.eq x$ is not heavy; the new pool is the set $Q_2$ of light members of $Q_1$, and the phase ends.

*Lemma 10 (the last step).* $w(Q without Q_2) >= alpha$.

_Proof._ Suppose $w(Q without Q_2) < alpha$. Then each colour has weight more than $1\/2 - alpha = (2q - 1) alpha$ in $Q_2$. Choose $A_1, dots, A_(2q) in Q_2$ one by one, the first $q$ of colour $0$ and the others of colour $1$, such that $A_k in.not N(A_1) union dots.c union N(A_(k - 1))$. This is possible: the excluded members have weight less than $(k - 1) alpha <= (2q - 1) alpha$, since every $A_i$ is light, so the colour needed at step $k$ keeps positive weight. For $i < k$, $A_k in.not N(A_i)$ says that the petals $A_k without T$ and $A_i without T$ are disjoint (a pattern equal to $T$ may be chosen several times). So $A_1, dots, A_(2q)$ is a witness of size $q = B + 1$ with core $T$, contrary to the definition of $B$. $square$

The weight lost in Lemma 10 is counted from the start of the phase; it includes what Step 1 removed.

_Proof of Theorem 5(a)._ In every branch of a phase the weight lost is at least $alpha$: in Step 1 it is more than $1 - alpha >= alpha$ when an element is named, and at least $alpha$ by the test when the phase ends after Step 1; in Step 2 it was shown above for a heavy pattern, and Lemma 10 covers the last case. This holds for every input, promised or not. By Lemma 9 every phase multiplies the potential by at most $1 - alpha$. Initially $Phi(P) = a_0 a_1 <= d^2\/4$, since $a_0 + a_1 = d$, and $Phi(Q) >= 1$ at the start of every phase, since both colours are present. So if $k + 1$ phases are started, $1 <= (1 - alpha)^k d^2\/4 <= e^(-alpha k) d^2\/4$, and $k <= ln(d^2\/4)\/alpha = 8 (B + 1) ln(d\/2)$. A phase costs at most $2 ceil(log d) + 3$ bits: at most $2 + ceil(log d)$ if an element is named in Step 1, and at most $2 + 1 + 2 ceil(log d)$ if a heavy pattern is named in Step 2. On a promised input the pool always contains $x inter y$; at the end it is monochromatic and nonempty, so the output is $c(x inter y)$. $square$

The players' computations take time polynomial in $d$ and $n$.

== Embedding a witness

*Lemma 11 (embedding).* Let $A_1, dots, A_(2b)$ be a witness with core $T$ and petals $E_i = A_i without T$. For $u in {0, 1}^(2b)$ put $X(u) = T union union.big_(i : u_i = 1) E_i$. Then $X(u) inter X(v) = T union union.big_(i : u_i v_i = 1) E_i$. In particular, if $u$ and $v$ share exactly one index $i$ (that is, $u_i = v_i = 1$ and $u_j v_j = 0$ for $j != i$), then $X(u) inter X(v) = A_i in P$.

_Proof._ The petals are pairwise disjoint and disjoint from $T$. $square$

Thus a protocol for $(P, c)$, run on $X(u)$ and $X(v)$, solves with the same cost the following problem on ${0, 1}^(2b) times {0, 1}^(2b)$: on every pair $(u, v)$ that shares exactly one index $i$, output $c_i = c(A_i)$; nothing is required on other pairs. The map $u |-> X(u)$ need not be injective (petals may be empty).

== The deterministic lower bound

We identify ${0, 1}^s$ with the subsets of $[s]$.

*Lemma 12.* Let $cal(U), cal(V) subset.eq {0, 1}^s$ be such that $|u inter v| != 1$ for all $u in cal(U)$, $v in cal(V)$. Then $cal(U) times cal(V)$ contains at most $2^s$ disjoint pairs.

_Proof._ This is the counting argument of Kaibel and Weltge \[13\]. Induction on $s$; for $s = 0$ there is at most one pair. For $s >= 1$ split the disjoint pairs $(u, v)$ according to $(u_s, v_s) in {(1, 0), (0, 1), (0, 0)}$. Let $cal(U)' = {u without {s} : u in cal(U)}$, $cal(V)_0 = {v in cal(V) : s in.not v}$, and symmetrically $cal(U)_0$, $cal(V)'$; the rectangles $cal(U)' times cal(V)_0$ and $cal(U)_0 times cal(V)'$ again have no intersections of size $1$, since removing $s$ from one set does not change its intersection with a set not containing $s$. Send a pair with $u_s = 1$ to the disjoint pair $(u without {s}, v)$ of the first rectangle, a pair with $v_s = 1$ to $(u, v without {s})$ in the second, and a pair with $u_s = v_s = 0$ to itself, in the first rectangle if $u union {s} in.not cal(U)$ and in the second otherwise. In the second case $v union {s} in.not cal(V)$, since otherwise $(u union {s}) inter (v union {s}) = {s}$. Hence no two pairs are sent to the same pair of the same rectangle: in the first rectangle a pair $(u, v)$ with $u_s = v_s = 0$ is used only if $u union {s} in.not cal(U)$, so it is not also the image of $(u union {s}, v)$, and symmetrically in the second. By induction there are at most $2^(s - 1) + 2^(s - 1)$ disjoint pairs. $square$

_Proof of Theorem 5(b)._ Let a protocol tree of depth $D$ solve $(P, c)$ and take a witness of size $b = B$. By Lemma 11 the leaves partition ${0, 1}^(2b) times {0, 1}^(2b)$ into at most $2^D$ rectangles, each with an output bit. Let $L$ be a leaf with output $o$, let $I$ be the set of indices $i$ with $c_i = o$ and $J$ the others; $|I| = |J| = b$. No pair in $L$ shares exactly one index if that index lies in $J$. Fix disjoint $u_I, v_I in {0, 1}^I$ ($3^b$ choices). The pairs $(u_J, v_J)$ for which $(u_I u_J, v_I v_J)$ lies in $L$ form a rectangle on $J$ with no intersection of size $1$, so by Lemma 12 it contains at most $2^b$ disjoint pairs. Hence $L$ contains at most $3^b 2^b$ of the $3^(2b)$ disjoint pairs, and $2^D >= 3^(2b) \/ (3^b 2^b) = (3\/2)^b$. $square$

The disjoint pairs, whose intersection is $T$, need not be promised; the argument only uses the pairs that share one index.

== The randomized lower bound

_Proof of Theorem 5(c)._ Take a witness of size $b = B$, put $s = 2b$, and fix a public-coin protocol of worst-case cost $R$ with error at most $1\/3$ on promised pairs, run as in Lemma 11. Fix the coins. The protocol is then deterministic; let $Pi$ be its transcript followed by the output bit (sent by the player who outputs). The inputs leading to a given value of $Pi$ form a rectangle, and $H(Pi) <= C = R + 1$.

Draw the inputs as follows, independently for $i = 1, dots, s$: an owner $W_i in {"Alice", "Bob"}$ and a bit $U_i$, both uniform; $(u_i, v_i) = (U_i, 0)$ if Alice owns $i$ and $(0, U_i)$ otherwise. All such pairs are disjoint. Given $W = (W_1, dots, W_s)$, the inputs $u$ and $v$ are independent, and so are $U_1, dots, U_s$. Hence, for every fixed $W$,
$ sum_i I(Pi; U_i) <= I(Pi; U_1, dots, U_s) <= H(Pi) <= C. $
Indeed, at fixed coins there are at most $2^C$ leaves; each message, including the appended bit, restricts only its sender's input at a fixed prefix. One may truncate other paths at the cost cap and give them a default output. In bits, $H(P) = -sum_t P(t) log P(t)$ and $I(A;B) = H(A) - H(A | B) = H(B) - H(B | A)$ by expansion. The first inequality uses additivity of entropy for independent bits and subadditivity after conditioning on the transcript. The latter follows by comparing the joint law with the product of its marginals, and the leaf bound by comparing with the uniform law: in each case the difference is a nonnegative relative entropy, by Jensen's inequality for $-ln$. Conditional entropies are averages.
Fix $i$ and the owners $W_(-i)$ of the other indices. For $g, h in {0, 1}$ let $P_(g h)$ be the distribution of $Pi$ when $(u_i, v_i) = (g, h)$ and the other indices are drawn as above, and let $rho(P, P') = (sum_t (sqrt(P(t)) - sqrt(P'(t)))^2)^(1\/2)$ be the Hellinger distance. We use three standard facts (Bar-Yossef, Jayram, Kumar and Sivakumar \[12\]). \
(i) If $Z$ is a uniform bit and $Pi$ has distribution $P$ given $Z = 0$ and $P'$ given $Z = 1$, then $rho(P, P')^2 <= 4 ln 2 dot I(Pi; Z)$. Indeed, with $K = (P + P')\/2$ and divergences in nats, $D(P parallel K) >= -2 ln sum_t sqrt(P(t) K(t)) >= 2 (1 - sum_t sqrt(P(t) K(t))) = rho(P, K)^2$, and $rho(P, P')^2 <= 2 rho(P, K)^2 + 2 rho(P', K)^2 <= 2 (D(P parallel K) + D(P' parallel K))$, which is $4 ln 2$ times the mutual information in bits. \
(ii) $|P(cal(E)) - P'(cal(E))| <= rho(P, P')$ for every event $cal(E)$, by the Cauchy–Schwarz inequality and $sum_t (sqrt(P(t)) + sqrt(P'(t)))^2 <= 4$. \
(iii) (Cut and paste.) $P_(g h)(t) = beta_g (t) gamma_h (t)$ for functions $beta, gamma$, since the inputs leading to $t$ form a rectangle and the other indices of $u$ and of $v$ are independent; so $P_(00) P_(11) = P_(01) P_(10)$ pointwise, and $rho(P_(00), P_(11)) = rho(P_(01), P_(10)) <= rho_A + rho_B$, where $rho_A = rho(P_(00), P_(10))$ and $rho_B = rho(P_(00), P_(01))$. \
If Alice owns $i$, then $Pi$ is a fair mixture of $P_(00)$ and $P_(10)$ selected by $U_i$, and if Bob owns $i$, of $P_(00)$ and $P_(01)$. By (i), $rho_A^2 + rho_B^2 <= 8 ln 2 dot bb(E)_(W_i) I(Pi; U_i | W)$. Averaging over $W_(-i)$ and summing over $i$,
$ sum_i bb(E) (rho_A^2 + rho_B^2) <= 8 ln 2 dot C, $
and this remains true after averaging over the coins.

Let $p$ be the probability of output $1$ under the distribution above, and $p_i$ the probability of output $1$ when $(u_i, v_i) = (1, 1)$ and the other indices are drawn as above. Those pairs share exactly the index $i$, so $p_i >= 2\/3$ if $c_i = 1$ and $p_i <= 1\/3$ if $c_i = 0$. For fixed coins and $W_(-i)$ the distribution of $Pi$ is $P_(00)\/2 + P_(10)\/4 + P_(01)\/4$, so by (ii), (iii) and the triangle inequality the probabilities of output $1$ under it and under $P_(11)$ differ by at most
$ & rho(P_(11), P_(00))\/2 + rho(P_(11), P_(10))\/4 + rho(P_(11), P_(01))\/4 \
  & <= (rho_A + rho_B)\/2 + (2 rho_A + rho_B)\/4 + (rho_A + 2 rho_B)\/4 = 5 (rho_A + rho_B)\/4. $
Averaging, $(p_i - p)^2 <= (25\/16) (bb(E)(rho_A + rho_B))^2 <= (25\/8) bb(E)(rho_A^2 + rho_B^2)$, so $sum_i (p_i - p)^2 <= 25 ln 2 dot C$. Pair each index of colour $1$ with an index of colour $0$; for such a pair, $(p_i - p)^2 + (p_j - p)^2 >= (p_i - p_j)^2\/2 >= 1\/18$. Hence $b\/18 <= 25 ln 2 dot (R + 1)$, that is, $B <= 450 ln 2 dot (R + 1)$. $square$

Both colours are compared with the same distribution on disjoint pairs, on which no answer is required.

== Bounded approximations of small rank

_Proof of Theorem 5(d)._ Take a witness of size $b = B$, put $s = 2b$, and let $M'(u, v) = M(X(u), X(v))$ for $u, v in {0, 1}^s$. Then $M'$ has entries in $[0, 1]$ and rank at most $r$, and $|M'(u, v) - c_i| <= 1\/3$ if $u, v$ share exactly the index $i$.

_Distributions._ For $z in [0, 1]$ let $mu_z$ be the distribution on ${0, 1}^2$ with $mu_z (0 0) = (1 + z)\/3$, $mu_z (0 1) = mu_z (1 0) = (1 - z)\/3$ and $mu_z (1 1) = z\/3$. Both marginals of $mu_z$ are the distribution $pi$ on ${0, 1}$ with $pi(1) = 1\/3$. With $h(0) = -1\/sqrt(2)$ and $h(1) = sqrt(2)$, which has mean $0$ and variance $1$ under $pi$, one checks $mu_z (g, g') = pi(g) pi(g') (1 + kappa h(g) h(g'))$ with $kappa = (3z - 1)\/2$. For $V subset.eq [s]$ let $F_V (z)$ be the expectation of $M'(u, v)$ when the pairs $(u_i, v_i)$ are independent, with law $mu_z$ for $i in V$ and $mu_0$ for $i in.not V$.

_Expansion._ Write $pi(u) = product_i pi(u_i)$, $chi_S (u) = product_(i in S) h(u_i)$ for $S subset.eq [s]$, and $kappa_i = kappa$ for $i in V$, $kappa_i = -1\/2$ otherwise. Expanding $product_i (1 + kappa_i h(u_i) h(v_i))$ gives
$ F_V (z) = sum_(S subset.eq [s]) (product_(i in S) kappa_i) m_S, quad m_S = sum_(u, v) pi(u) pi(v) chi_S (u) M'(u, v) chi_S (v). $
The vectors $e_S = (sqrt(pi(u)) chi_S (u))_u$ form an orthonormal basis of $RR^(2^s)$, and $m_S = e_S^top N e_S$ for $N(u, v) = sqrt(pi(u)) M'(u, v) sqrt(pi(v))$, a matrix of rank at most $r$ with $norm(N)_F^2 = sum pi(u) pi(v) M'(u, v)^2 <= 1$. For signs $epsilon_S$, $sum_S epsilon_S m_S = op("tr")(E N)$ with the orthogonal matrix $E = sum_S epsilon_S e_S e_S^top$, so $sum_S |m_S| <= norm(N)_* <= sqrt(r) norm(N)_F <= sqrt(r)$ (nuclear and Frobenius norms). Grouping by $j = |S inter V|$, $F_V (z) = G_V (kappa) = sum_j a_j kappa^j$ with $sum_j |a_j| <= sqrt(r)$.

One can also see the coefficient bound directly. In the basis $(e_S)$ let $A$ represent $N$ and let $Q$ project orthogonally onto the column space of $A$. Then $A = Q A$, $norm(Q)_F^2 = op("rk")(Q) <= r$, and $sum_S |m_S| <= sum_(S,T) |Q_(S T) A_(T S)| <= sqrt(r)$ by Cauchy–Schwarz.

_The derivative at $z = 0$ is small._ For $z in [0, 2\/3]$, that is $kappa in [-1\/2, 1\/2]$, $F_V (z)$ is an average of entries of $M'$, so $|G_V| <= 1$ there. Let $G_m$ be the part of degree at most $m$ of $G_V$. On $[-1\/2, 1\/2]$, $|G_V - G_m| <= sqrt(r) 2^(-m - 1)$, and at $kappa = -1\/2$ the derivatives differ by at most $sum_(j > m) j |a_j| 2^(1 - j) <= (m + 1) 2^(-m) sqrt(r)$. With $L = ceil(log(2 + r)) >= 1$ we have $sqrt(r) <= 2^(L\/2)$ and $m = 2L + 5$, so $sqrt(r) 2^(-m - 1) <= 1$ and $(3\/2)(m + 1) 2^(-m) sqrt(r) <= (3\/2)(2L + 6) 2^(-3L\/2 - 5) <= 1$. Thus $|G_m| <= 2$ on $[-1\/2, 1\/2]$, and Markov's inequality for polynomials (a polynomial $f$ of degree at most $m$ satisfies $|f'| <= 2 m^2 ell^(-1) max |f|$ on an interval of length $ell$; see \[14\]) gives $|G'_m (-1\/2)| <= 4 m^2$. Since $dif kappa \/ dif z = 3\/2$,
$ |F'_V (0)| <= (3\/2)(4 m^2 + (m + 1) 2^(-m) sqrt(r)) <= 6 m^2 + 1. $

For the endpoint inequality used here, interpolate a degree-at-most-$m$ polynomial $f$ on $[-1,1]$ at $x_j = cos(j pi\/m)$, $0 <= j <= m$. The derivative at one of the Lagrange basis polynomial $L_j(x) = product_(t != j) (x-x_t)\/(x_j-x_t)$ has sign $(-1)^j$: for $j > 0$ differentiate the factor vanishing at one and count negative denominators; for $j=0$, $L'_0(1) = sum_(t>0) 1\/(1-x_t) > 0$. Thus $sum_j |L'_j(1)|$ equals the derivative at one of the polynomial interpolating $(-1)^j$. This is $cos(m arccos x)$ by the cosine recurrence, with derivative $m^2$ at one by the limit of $(1-cos(m theta))\/(1-cos theta)$. Hence $|f'(1)| <= m^2 max |f|$; take $f(x) = G_m(-x\/2)$.

_The derivative at $z = 0$ is large._ The derivative of $mu_z$ is $delta = (1\/3, -1\/3, -1\/3, 1\/3)$ on $(00, 01, 10, 11)$. Let $bb(E)_0$ denote expectation when all pairs have law $mu_0$, $theta_0 = bb(E)_0 M'$, $e_i^(g h)$ the expectation when $(u_i, v_i) = (g, h)$ and the other pairs have law $mu_0$, $theta_i = e_i^(11)$, and $Z_i = [(u_i, v_i) = (0, 0)]$. Since $theta_0 = (e_i^(00) + e_i^(01) + e_i^(10))\/3$,
$ F'_V (0) = sum_(i in V) (theta_i + e_i^(00) - e_i^(01) - e_i^(10))\/3 = sum_(i in V) ((theta_i - theta_0)\/3 + 2 bb(E)_0 [(M' - 1\/2)(Z_i - 1\/3)]). $
Let $V_1$ and $V_0$ be the indices of colour $1$ and $0$, and $sigma_i = 1$ on $V_1$, $sigma_i = -1$ on $V_0$. A pair with $(u_i, v_i) = (1, 1)$ and the other pairs disjoint shares exactly the index $i$, so $theta_i >= 2\/3$ on $V_1$ and $theta_i <= 1\/3$ on $V_0$; as $sum_i sigma_i = 0$,
$ F'_(V_1)(0) - F'_(V_0)(0) = 1\/3 sum_i sigma_i theta_i + 2 bb(E)_0 [(M' - 1\/2) sum_i sigma_i (Z_i - 1\/3)] >= b\/9 - (2\/3) sqrt(b), $
because $|M' - 1\/2| <= 1\/2$ and the $Z_i$ are independent with variance $2\/9$ under $bb(E)_0$. With the upper bound, $b\/9 - (2\/3) sqrt(b) <= 12 m^2 + 2$, and since $(2\/3) sqrt(b) <= b\/18 + 2$ we get $b <= 216 m^2 + 72$. $square$

The term $bb(E)_0 [(M' - 1\/2) sum_i sigma_i (Z_i - 1\/3)]$ need not vanish, since $M'$ may depend on the inputs and not only on their intersection; this is why it is estimated rather than dropped.

== Remarks on this section

_Total functions._ If $P$ consists of all $2^n$ subsets of $[n]$, the problem is the total AND-function $(x, y) |-> c(x inter y)$ and $d = 2^n$; then Corollary 6 gives $O(n^2 log^2 (2 + r))$, which is much weaker than the theorem of Knop, Lovett, McGuire and Yuan \[11\], who bound the deterministic complexity of total AND-functions by a polynomial in the logarithm of the rank, up to a factor $log n$. The point of Theorem 5 is the promise setting with a list of $d$ patterns, where the approximating matrix is arbitrary off the promise and the bounds depend on $d$ but not on $n$.

_Techniques._ Part (c) is the information-complexity argument for disjointness of Bar-Yossef, Jayram, Kumar and Sivakumar \[12\], applied to two colours compared with a common distribution; part (b) uses the counting argument of Kaibel and Weltge \[13\]; the use of Markov's inequality in part (d) is familiar from the study of approximate degree (Nisan and Szegedy \[15\]). We could not find Theorem 5 or the packing number $B$ in the literature.

= Related work

_Partitions and covers._ Aho, Ullman and Yannakakis \[1\] showed that the deterministic complexity of a function is at most a constant times the product of its two nondeterministic complexities; in particular $Dcc(F) = O(log^2 chi(F))$, where $chi(F)$ is the least number of monochromatic rectangles partitioning the matrix of $F$ (this is the form in which the bound is quoted in \[2, 3\]; see also \[7\]). Their bound is explicit, $(kappa_0 + 1)(kappa_1 + 1)$ in terms of the two nondeterministic complexities $kappa_0, kappa_1$, which gives $Dcc(F) <= (ceil(log chi) + 1)^2$ for Boolean $F$; Corollary 2 recovers the partition form with a worse constant. We do not see an implication in either direction between Theorem 1 and the cover form: the intersection encoding of a cover by $C$ rectangles has as answers the sets of rectangles containing a pair, of which there can be far more than $C$, and conversely we do not know how to bound the cover numbers of the answer classes of an intersection problem in terms of $d$. The clique versus independent set problem of Yannakakis \[9\] is a well-known instance of the cover form. Göös, Pitassi and Watson \[2\] showed that $log chi$ does not determine $Dcc$ up to a constant factor, with a separation of power $1.5$, and Ambainis, Kokainis and Kothari \[3\] obtained a separation of power $2 - o(1)$; Proposition 3 transfers the latter to our setting.

_Meets in lattices._ Lovász and Saks \[4\] (with a conference version in 1988) study problems of the form $f(x and y)$ for elements $x, y$ of a finite lattice, notably deciding whether $x and y = 0$, with bounds via the Möbius function. The closest relative of our problem is their alignment problem, in which the inputs range over an intersection-closed family of sets and the players must decide whether $x inter y = emptyset$. Ahlswede, Cai and Tamm \[5\] study communication problems in lattices with bounds in terms of parameters of the lattice. Our problem is a meet problem in the Boolean lattice restricted to inputs from $X times Y$, and our parameter is the number of meets that occur, which can be much smaller than any parameter of the lattice generated by the inputs. Known results already give a polylogarithmic bound in this parameter, though with exponent $3$:

*Proposition 4 (a polylogarithmic bound from known results).* If $d >= 2$ then $Dcc(X, Y) = O(log^3 d)$.

_Proof._ Let $mu$ be the Möbius function of the finite poset $(P, subset.eq)$; thus for $S subset.eq T$ in $P$, $sum_(U in P, med S subset.eq U subset.eq T) mu(S, U)$ is $1$ if $S = T$ and $0$ otherwise.

(i) _Möbius inversion._ For $S in P$ and $(x, y) in X times Y$,
$ [x inter y = S] = sum_(U in P, med U supset.eq S) mu(S, U) [U subset.eq x] [U subset.eq y]. $
Indeed, $U subset.eq x$ and $U subset.eq y$ if and only if $U subset.eq x inter y$, so the sum runs over the $U in P$ with $S subset.eq U subset.eq x inter y$. If $S subset.eq.not x inter y$ this range is empty and both sides are $0$. Otherwise, since $x inter y in P$, the range is the interval of $P$ from $S$ to its top element $x inter y$, and the sum is $[S = x inter y]$ by the defining property of $mu$. This is the only place where $x inter y in P$ is used, and it holds because every pair of $X times Y$ is an input.

(ii) _Rank._ Let $Q subset.eq P$ be an up-set ($U in Q$, $U subset.eq U' in P$ imply $U' in Q$), let $C_Q$ be the $0\/1$ matrix with rows $X$, columns $Y$ and entries $[x inter y in Q]$, and let $J$ be the all-one matrix. Summing (i) over $S in Q$, resp. over $S in P without Q$, writes $C_Q$, resp. $J - C_Q$, as a linear combination of the $d$ rank-one matrices $([U subset.eq x][U subset.eq y])_(x, y)$, $U in P$, since $x inter y in P$ for every entry. Hence $op("rk")(C_Q) <= d$ and $op("rk")(J - C_Q) <= d$.

(iii) _Cover._ The ones of $C_Q$ are covered by the $|Q| <= d$ rectangles $R_U = {x in X : U subset.eq x} times {y in Y : U subset.eq y}$, $U in Q$: a pair with $x inter y in Q$ lies in $R_(x inter y)$; and every pair in $R_U$ has $U subset.eq x inter y in P$, hence $x inter y in Q$ because $Q$ is an up-set, so $R_U$ contains only ones. Thus the nondeterministic complexity of $C_Q$ is at most $ceil(log d)$.

(iv) _One predicate._ By the rank–cover bound of Lovász and Saks (stated in Lovász's survey \[10\], attributed there to \[4\]), a Boolean function $f$ with matrix $M_f$ and nondeterministic complexity $N^1(f)$ (the logarithm of the least number of rectangles covering the ones) has $Dcc(f) = O((log op("rk")(J - M_f) + 1)(N^1(f) + 1))$. By (ii) and (iii), $C_Q$ can be computed on $X times Y$ with $O(log^2 d)$ bits, for every up-set $Q$.

(v) _Binary search._ Fix a linear extension $U_1, dots, U_d$ of $P$ ($U_i subset.eq U_j$ implies $i <= j$). The players maintain an interval $I = {U_l, dots, U_h}$ known to contain $x inter y$, starting with $l = 1$, $h = d$. While $l < h$, let $m = ceil((l + h)\/2)$, let $Q$ be the up-closure in $P$ of ${U_m, dots, U_h}$, and compute $C_Q (x, y)$ by (iv). For $T = U_i in I$ we have $T in Q$ if and only if $m <= i$: if $T in Q$ then $U_k subset.eq T$ for some $k >= m$, so $i >= k >= m$; the converse is clear. So the answer tells the players whether $x inter y$ lies in ${U_m, dots, U_h}$ or in ${U_l, dots, U_(m - 1)}$, and they continue with that interval, which has at most $ceil(|I| \/ 2)$ elements. After $ceil(log d)$ rounds $I$ is a singleton, which is $x inter y$. The total cost is $O(log^3 d)$. $square$

Theorem 1 improves the exponent from $3$ to the optimal $2$ (Proposition 3), with the explicit constant $30 b^2 + 6$, by a direct argument that does not use ranks.

_Exact set intersection._ Protocols that compute $x inter y$ for subsets of $[n]$ of size at most $k$ are measured in terms of $n$ and $k$; Brody, Chakrabarti, Kondapally, Woodruff and Yaroslavtsev \[6\] give randomized protocols with $O(k)$ bits, matching the $Omega(k)$ lower bound from disjointness, while the trivial deterministic protocol (Alice sends her set, Bob replies with the intersection) uses $O(k log(n\/k))$ bits. For these families $b = Theta(k log(n\/k))$ in general, so Theorem 1 gives nothing new there; its point is the parameter $d$.

As Proposition 4 shows, a polylogarithmic bound in $d$ follows from known results; we are not aware of the bound $O(log^2 d)$ of Theorem 1, with the optimal exponent $2$, in the literature.

= Exact recovery on two layers

Alice and Bob hold $k$-subsets $x,y$ of $[n]$ with $g = n - 2k >= 0$. A public list $cal(F)$ contains $d >= 1$ distinct attainable labels, possibly including $emptyset$. The only promise needed is $Z = x inter y in cal(F)$; we can further restrict the inputs arbitrarily. Both players must learn $Z$. Computation on private or public data is free.

*Theorem 7 (bounded frequency).* Suppose each coordinate belongs to at most $h >= 1$ labels. If every nonempty label has size at least $g$, there is a deterministic protocol for exact recovery using
$ O(h^2 log^2 (2d)) $
bits. In particular the nonempty sizes can be arbitrary at $n = 2k$. More generally, with minimum nonempty size $s$, the cost is $O(h^2 (1 + g\/s)^2 log^2 (2d))$. A list consisting only of $emptyset$ requires no communication.

The key identity is $|[n] without (x union y)| = g + |Z|$. It bounds how far the players' local measurements can disagree when the true label is small. A large label can invalidate that bound. We first show how to recognize when a large disagreement is itself enough to answer the question being asked.

== Encoding a bounded difference

*Lemma 13.* For public $p >= 1$, $K >= 1$, let Alice know $a in [0,1]^p$ and Bob know $b in [0,1]^p$, with $norm(a-b)_1 <= K$. A deterministic one-way message of $O(K^2 log(2p))$ bits lets Bob estimate every coordinate of $a-b$ to absolute error strictly less than $1\/8$.

_Proof._ Choose $m = ceil(8192 K^2 ln(2p))$ and fix a public $m times p$ sign matrix $A$ with distinct columns satisfying $|A_i^top A_j| <= m\/(32K)$ for $i != j$. Indeed, independent uniform signs fail the bound for a given pair with probability at most $2 exp(-m\/(2048K^2))$ by the exponential tail bound for sums of independent signs, so the union bound suffices. Put $u(a) = floor(16 A a)$ coordinatewise. Sending these integers separately could cost more than $O(m)$ bits. We construct a single finite set $E$ containing all possible differences $u(a)-u(b)$, independently of $b$, with $log |E| = O(m)$.

For the tail bound, an inner product of two different random columns is a sum of $m$ independent fair signs. Its exponential moment at $t$ is $(cosh t)^m <= exp(m t^2\/2)$ by the power series. Apply the exponential bound to both signs of the sum with $t = 1\/(32K)$.

Write $z = a-b$. A random vector $D$ takes the value $K op("sgn")(z_i) A_i$ with probability $|z_i|\/K$ for each $i$, and zero with the remaining probability. Its mean is $A z$ and its expected squared norm is at most $K^2 m$. The average of $t = ceil(K^2)$ independent copies therefore has expected squared distance from $A z$ at most $K^2 m\/t <= m$. Some such average $c$ satisfies $norm(A z - c)_2 <= sqrt(m)$, among at most $(2p+1)^t$ possible centres. The logarithm of this count is $O(m)$.

Taking the difference of the two floors changes each coordinate of $16 A z$ by less than one. Thus $u(a)-u(b)$ lies within $17 sqrt(m)$ of $16c$. Rounding $16c$ to an integer vector leaves an integer offset of norm at most $18 sqrt(m)$, hence of absolute sum at most $18m$ by Cauchy–Schwarz. Take $E$ to be the union over the rounded centres of all these translates of the integer ball of absolute sum at most $18m$. There are at most $2^m binom(19m,m)$ offsets per centre, by signs and stars and bars, as required.

On the integer points of $[-16p,16p]^m$ join distinct points whose difference lies in $E-E$. Degree is at most $|E|^2$. Fix a public greedy colouring with at most $|E|^2 + 1$ colours. Alice sends the colour of $u(a)$. In the box intersected with $u(b)+E$ there is exactly one point of this colour: $u(a)$ is present, and any two distinct candidates are adjacent. This auxiliary colouring has nothing to do with a prescribed colour of the answer.

Bob returns the estimate $A^top (u(a)\/16 - A b)\/m$. The floor contributes at most $1\/16$ to each error. The diagonal of $A^top A\/m$ is one and the other terms contribute at most $norm(z)_1\/(32K) <= 1\/32$. The sum is below $1\/8$. All choices can be fixed before the inputs arrive; for rational data one can round $K$ up and use finite search. No real number or random seed is sent. $square$

== Testing a prefix

Sort the nonempty labels by decreasing size, with public tie breaking. For a nonempty prefix $I$ let $L$ be its smallest size. Give each $S_i in I$ a public probability measure $w_i$ supported on $S_i$, possibly different for different prefixes. Write $w_i(U)$ for its mass on $U$ and set
$ W = sum_(i in I) w_i, quad P = max_(S in cal(F)) W(S), quad N = max_(|U| <= g+L) W(U). $
Here we identify labels with their indices; $P$ is a number local to this test, not the list of Section 5. The maximum for $N$ sums the largest $g+L$ coordinate weights. In particular $P >= 1$.

*Lemma 14 (prefix test).* Both players can determine whether $Z in I$ in $O((P+N)^2 log(2d))$ deterministic bits. If $P+N <= H$ on the prefixes queried by a balanced binary search, they can recover $Z$ in $O(H^2 log^2(2d))$ bits.

_Proof._ Alice computes $a_i = w_i(x)$ and Bob computes $b_i = 1 - w_i(y)$. With $M = [n] without (x union y)$ we have
$ z_i = a_i-b_i = w_i(Z)-w_i(M), quad sum_(i in I) max(z_i,0) <= W(Z) <= P. $
If $Z in.not I$, then $|Z| <= L$ even across a tie. Only in this case do we use $|M| = g + |Z| <= g + L$, giving $sum_i z_i >= -N$.

Alice sends $floor(4 sum_i a_i)$, an integer between $0$ and $4d$. Bob divides by four and subtracts $sum_i b_i$ to get $q$ with $q <= sum_i z_i < q + 1\/4$. If $q < -N - 1\/4$, he announces _present_: absence would contradict the preceding inequality. Otherwise he signals continuation, and
$ norm(z)_1 = 2 sum_i max(z_i,0) - sum_i z_i <= 2P + N + 1. $
Thus a very negative sum needs no estimate, and every other sum permits Lemma 13 with $K = 2P + N + 1$.

Bob sends the indices with estimate at least $3\/4$ and $S_i subset.eq y$. There are at most $2P$ of them, since each has $z_i > 1\/2$. Alice announces whether any named label is contained in $x$. If $Z in I$, its own score is one, and it passes both tests. Conversely a successful label satisfies $S_i subset.eq Z$. If $Z$ were absent, $|S_i| >= L >= |Z|$ would give $S_i = Z$, a contradiction. The containment tests must use the _whole_ label: a measure can concentrate on a proper subset.

The integer, flags and length-delimited list cost $O((1+P) log(2d))$ bits, in addition to the message of Lemma 13. Use fixed public caps, returning a default bit for failed decoding or an oversized list, so the test gives a public bit at the same cost even outside its promise. Search for the first prefix with answer yes, appending an always-yes sentinel for the empty label if present. The search uses $O(log(2d))$ tests. $square$

== Shielding large loads

_Proof of Theorem 7._ A fixed prefix need not have small $P$. Even at frequency two, one large label can contain arbitrarily many disjoint smaller labels, each contributing one to its load. Instead we recompute which labels to test after each answer.

Let $Q$ be the current list of $m >= 2$ possibilities, initially $cal(F)$. Sum the uniform probability measures on all its nonempty labels to get $V$. Call a label $S in Q$ light if $V(S) <= 4h$. Then
$ sum_(S in Q) V(S) = sum_(j in [n]) V({j}) |{S in Q : j in S}| <= h m. $
Thus more than $3m\/4$ labels are light. Let $ell$ be their number. Sort just the light list by decreasing size, empty last. Take its first $floor(ell\/2)$ labels as $I$. This is nonempty and omits the empty label. Use the single test of Lemma 14 on the light list, not on $Q$, with uniform measures. On that list $W <= V$ coordinatewise, so $P <= 4h$. Each coordinate has $W$-weight at most $h\/L$, and hence
$ N <= h (g+L)\/L <= 2h $
when $L >= g$. For general $s$ the last bound becomes $h(1+g\/s)$.

Keep the indicated half of the light list and _every nonlight label_, regardless of the answer. If $Z$ is light the test is correct; otherwise either bit preserves it. At least $floor(ell\/2) >= m\/4$ labels disappear (for $m = 2,3$ all are light; for $m >= 4$ use $floor(ell\/2) >= (ell-1)\/2$). After $O(log(2d))$ single tests one label remains. Both know it, and the costs of Lemma 14 give the stated bounds. $square$

_Representatives._ The same proof works with a public subset of each nonempty label of size at least a fraction $rho > 0$ of that label. Use uniform measures on these subsets. Require that on their union each coordinate belongs to at most $h$ _original labels_. This is exactly the frequency needed by the double count, and now $N <= 2h\/rho$ for $s >= g$, giving $O((h\/rho)^2 log^2(2d))$ bits. For example, labels consisting of a common hub and distinct private leaves can use the leaves alone. Counting only occurrences in the representative subsets would not justify the double count.

_Scope._ The load condition is sufficient, not necessary. On a strictly nested chain the largest label receives the full mass of every prefix, yet testing containment in both inputs permits binary search along the chain. Recovery allows any prescribed colour to be computed locally; the converse fails even for a constant colour. Theorem 7 neither characterizes the complexity of a colour on layers nor transfers the lower bounds of Theorem 5 to restricted inputs.

= Deciding a colour on equal layers

Keep the notation of Section 7, but give each label $S in cal(F)$ a public colour $c(S) in {0,1}$. Both players must learn $c(Z)$, not necessarily $Z$. We allow any nonnegative integers $n,k$ with $g = n-2k >= 0$. A label is attainable precisely when $|S| <= k$: extend it to two $k$-sets by disjoint fillers outside $S$. Put
$ U = [n] without (x union y), quad u = |U| = g + |Z|, quad b_d = log(2d). $
A single colour needs no messages, covering in particular $k=0$ and the empty-only list.

A _layer packing_ of order $b >= 1$ is a witness as in Section 5 with core $A$, labels $S_1, dots, S_(2b)$ and the additional condition
$ sum_(i=1)^(2b) |S_i without A| <= min(k-|A|, g+|A|). $
Thus there are $b$ labels of each colour, all containing $A$, with pairwise disjoint petals outside $A$. The label $A$ may repeat with its own colour. At least $b$ petals are nonempty. Write $B$ for the maximum order, or zero if there is no packing, and put $q=B+1$. Unlike Section 5, a nonconstant colouring need not have $B >= 1$. We always use the original list and layers to compute $q$, even after filtering labels or removing points. Section 9 explains the two size constraints.

All protocols below are deterministic. Fix orders, ties, finite colourings and schedules publicly; existence by averaging does not require shared coins at run time. Computation and public preprocessing cost no bits. A name or stop symbol on a list of size $s >= 1$ costs $O(log(2s))$ bits. Impose the public count and bit bounds below, truncating unpromised paths and giving default replies on failed decoding or inconsistent outcomes. A subroutine called outside its own promise then still gives a bounded public reply, without any claim about its meaning. The upper bounds remain valid on restricted input families.

== Finishing from a public core

*Theorem 8 (core).* Given a public $T subset.eq Z$ with
$ 2q |Z without T| <= g+|T|, $ <layer-core>
both players can learn the colour in $O(q b_d^2)$ bits.

_Proof._ Keep only labels containing $T$ and satisfying @layer-core in place of $Z$. The public list always contains $Z$; stop when it is monochromatic. At the start of a phase with $m$ labels, freeze the set of points appearing in more than $2m\/3$ labels. Starting at $A=T$, add these frequent points outside $T$ in public order, stopping when at most $2m\/3$ labels contain $A$, or when the points run out. Each addition loses fewer than $m\/3$ labels, so at the first crossing strictly more than $m\/3$ still contain $A$.

Each player sends one bit testing containment of $A$ in that player's input. Joint success is equivalent to $A subset.eq Z$. At a crossing either result leaves at most $2m\/3$ labels; keep the corresponding sublist and start a new phase. Without a crossing, failure also suffices to shrink the list. On success without a crossing keep the labels containing $A$. Every point outside $A$ now occurs in at most $2m\/3$ of the phase-start labels.

Alice chooses current labels contained in $x$, greedily taking the first of the requested colour whose petal outside $A$ misses all previously chosen petals. If $A$ is a current label she requests only the opposite colour; otherwise she alternates colours starting with zero. Stop at the first impossible request, of colour $j$. This must happen by request $2q$. Otherwise take the first $2q$ successes in the alternating case, or $q$ successes and $q$ copies of $A$ in the other case. Each petal has size at most $(g+|T|)\/(2q)$ by the initial filter and $T subset.eq A$. Their total size is at most $g+|T| <= g+|A|$, and also at most $k-|A|$ by disjointness in $x without A$. This would give a layer packing of order $q$.

Alice sends the successful names in order and a stop. Both now know $j$ and the union $V$ of the chosen petals. Bob names any current label contained in $y$ and meeting $V$, or reports none. In the latter case $Z$ misses $V$; if its colour were $j$, Alice could have chosen $Z$ at the failed request. Both therefore output $1-j$. Otherwise choose publicly a point in the named label's intersection with $V$. It belongs to $Z$ and lies outside $A$. Retain just the labels containing it, at most $2m\/3$ of the phase-start list. No point address is sent, and the next phase starts again at $T$.

Each phase costs $O(q b_d)$ bits; every nonterminal one shrinks the list by a factor at most $2\/3$. This proves the bound, including $g=0$. $square$

== Testing public blocks

A _dictionary_ consists of $p >= 1$ public nonempty blocks of points, separately indexed even if some coincide. Each point occurs in at most $h >= 1$ blocks. Write $ell = log(2p)$. Bounds $h,w >= 1$ in what follows may be rounded up to integers at constant-factor cost, and the block frequency bound capped at $p$. On a tested sublist, use the uniform measures of Section 7:
$ a_C = |x inter C|\/|C|, quad b_C = 1-|y inter C|\/|C|, quad z_C = a_C-b_C = (|Z inter C|-|U inter C|)\/|C|. $
Write $z^+ = sum_C max(z_C,0)$ and $z^- = sum_C max(-z_C,0)$. Then $z^+ <= sum_C |Z inter C|\/|C|$, and if every tested size is at least $L>0$ then $z^- <= h u\/L$, by summing the contributions of points of $U$. Contained blocks score one. An empty sublist needs no messages for recovery.

_Recovery._ Suppose $z^+ <= P_0$ and $z^- <= H_0$. Use Lemma 13 with $K=1+P_0+H_0$. Bob reports every index with estimate at least $3\/4$, then a stop. This includes all contained blocks, and every reported score is greater than $1\/2$, so at most $min(p,floor(2P_0))$ names are needed. Both players send their containment bits for each reported block. Thus they know exactly which tested blocks lie in $Z$, for $O((1+P_0) ell)$ bits beyond the estimate.

_Decision shortcut._ As in Lemma 14, suppose instead that a negative answer to a public question would imply $z^- <= H_0$, while $z^+ <= P_0$ holds either way. Alice sends $floor(4 sum_C a_C)$ in $O(ell)$ bits. Bob divides by four and subtracts $sum_C b_C$, obtaining a lower estimate of $sum_C z_C$ short by less than $1\/4$. If it is below $-H_0-1\/4$, he signals an immediate yes. This gives no witness. Otherwise he signals continuation, and recovery applies with
$ norm(z)_1 = 2 z^+ - sum_C z_C <= 2P_0+H_0+1 = K. $

== Approximate dictionary covers

*Theorem 9 (approximate covers).* Suppose each $S in cal(F)$ contains a selection of at most $w >= 1$ dictionary blocks whose union misses at most $(g+|S|)\/(16q)$ of its points. Put $P = max_(S in cal(F)) sum_C |C inter S|\/|C|$ over the whole dictionary. A public core satisfying @layer-core can be found in
$ O((1+P+h w)^2 ell b_d + (1+P+q h w)^2 ell) $
bits. Add $O(q b_d^2)$ bits for the colour.

_Proof._ At a positive scale $lambda$ among the distinct sorted values of $g+|S|$, ask whether
$ g + abs(union.big_(C subset.eq Z, med |C| >= lambda\/(4w)) C) >= lambda\/2. $ <layer-scale>
As $lambda$ increases, the union can only shrink. A yes implies $u >= lambda\/2$. Conversely if $u >= lambda$, discarding small blocks of the chosen cover loses at most $lambda\/4$ additional points, so the left side is at least $u-u\/(16q)-lambda\/4 >= lambda\/2$. A no therefore implies $u < lambda$ and $z^- <= 4h w$ on the sublist of blocks of size at least $lambda\/(4w)$. Since $z^+ <= P$, use the decision shortcut with $H_0=4h w$; on continuation recover all contained tested blocks and evaluate @layer-scale publicly. Each decision costs $O((1+P+h w)^2 ell)$ bits.

By binary search with zero as an always-passing sentinel, find the largest passing scale in $O(b_d)$ decisions. If none positive passes then $u=0$, since a positive $u$ itself occurs and passes. Take $T=emptyset$ in this case. Otherwise $u <= lambda <= 2u$ at the largest passing scale. In one additional recovery test all blocks of size at least $lambda\/(16w q)$. Now $z^- <= 16h w q$ unconditionally; do not use the shortcut. The union $T$ of the verified contained blocks is public, lies in $Z$, and satisfies
$ |Z without T| <= (u+lambda)\/(16q) <= 3u\/(16q). $
As $3(2q+1) <= 16q$, we have $(2q+1)|Z without T| <= u$, equivalent to @layer-core. Neither the cover nor $u$ was communicated. The two costs give the result by Theorem 8. $square$

== Frequency bounded only for large labels

*Theorem 10 (all gaps).* Call $S$ large if $|S| > g\/(2q)$. If each point belongs to at most $h >= 1$ large labels, then
$ O(h^2 q^2 b_d^2) $
bits suffice for the colour, with no frequency bound on the other labels.

_Proof._ First recover a _name_ under the temporary promise that $Z$ is large. Bypass an empty large list and return the sole name for a singleton. With $m >= 2$ remaining large labels use these labels as blocks. As in Section 7.3, put $V(S)=sum_C |C inter S|\/|C|$. Interchanging sums gives $sum_S V(S) <= h m$, since each point of each $C$ belongs to at most $h$ labels. Thus the number $t$ with $V(S) <= 4h$ is greater than $3m\/4$. Call these labels light.

Sort only the light labels by decreasing size, with fixed ties. Test the first $floor(t\/2)$ and let $L$ be the last tested size. Under the further promise that $Z$ is light, existence of a tested label contained in $Z$ decides membership in this prefix. Indeed, outside the prefix $|Z| <= L$, so containment would force equality, even at a tie. In that case $u <= g+L <= (2q+1)L$ since $L>g\/(2q)$. Thus use the decision shortcut with $H_0=h(2q+1)$ and $P_0=4h$; on continuation recover and verify with $K=8h+h(2q+1)+1$.

Keep the indicated light half and _all_ nonlight labels. A nonlight truth could contain a tested proper subset, but either public reply, including a default, preserves it. At least $floor(t\/2) >= m\/4$ labels disappear: for $m >= 4$ use $(t-1)\/2 > 3m\/8-1\/2$, and for $m=2,3$ the prefix is nonempty. Thus $O(b_d)$ steps of $O(h^2 q^2 b_d)$ bits recover a large truth exactly.

Run this capped procedure even when the truth might be small. Jointly test containment of the returned label. A small truth cannot pass by size; on a large truth the name was correct. On failure or an empty large list, use Theorem 8 on the small candidates with $T=emptyset$. They satisfy @layer-core by size, and any packing in the sublist is a packing in the original list. $square$

= Incidence types and the layer packing number

Group points having identical membership in every listed label. Ignore the type belonging to no label. Each remaining type lies wholly inside or wholly outside $Z$. This lets us identify contained types from one-sided disagreements between two strings, rather than approximate every score.

== Choosing a threshold deterministically

*Lemma 15 (selection).* Consider a public uniform list of $N >= 1$ choices, repetitions allowed. At choice $j$ Alice and Bob privately compute respective binary strings $A(j),B(j)$ on the same publicly indexed positions, at most $p >= 1$ (pad with zero pairs). Write $n_(10),n_(01)$ for the two disagreement counts, with Alice's bit first. Suppose $n_(10) <= P_1$ at every choice and the uniform mean of $n_(01)$ is at most $K_1$. Put $H=max(1,ceil(log N))$. When $H=O(p ell)$, both parties can select a common choice and learn all its $10$ positions in
$ O((H+1+K_1+P_1) ell) $
bits.

_Proof._ The signed difference of Hamming weights $D(j)=|B(j)|-|A(j)|=n_(01)(j)-n_(10)(j)$ has mean at most $K_1$. Bisect into halves differing in size by at most one, down to a singleton. At each split each player sends the mean of that player's weight on each half rounded down to a multiple of $1\/(4H)$. The difference estimates each signed mean to within $1\/(4H)$. Descend into a half minimizing the estimate. Its true mean is at most the parent's plus $1\/(2H)$, since the parent is a size-weighted average. At depth at most $H$ the leaf has $D(j) <= K_1+1$. Each rounded number costs $O(log(2p H))=O(ell)$ bits.

At this leaf the Hamming distance is $D(j)+2 n_(10)(j) <= t = ceil(K_1+1+2P_1)$. Join distinct strings at distance at most $2t$. A ball of radius $2t$ has at most $(p+1)^(2t)$ strings by listing changed positions with zero padding. Greedy colouring lets Alice send her colour in $O(t ell)$ bits. Bob decodes uniquely in his radius-$t$ ball by the triangle inequality, then reports all $10$ positions in $O((1+P_1) ell)$ bits. The mean was used only to prove the guarantee. $square$

_The signs at a common threshold._ For a nonempty type $D$ wholly inside or disjoint from $Z$, use the bits $[a_D >= j\/p]$ and $[b_D >= j\/p]$, $1 <= j <= p$, with the scores of Section 8.2. Writing $v_+ = max(v,0)$, the fraction of thresholds giving $01$ satisfies
$ (floor(p b_D)-floor(p a_D))_+ \/ p <= (b_D-a_D)_+ + 1\/p = |D inter U|\/|D| + 1\/p. $ <type-sign>
Indeed, when $D inter Z=emptyset$ we have $b_D-a_D=|D inter U|\/|D| >= 0$. There are no $10$ crossings, and counting integers $p a_D < j <= p b_D$ gives the bound without positive parts. Disjointness here means disjointness from the truth, not from other types. When $D subset.eq Z$, $(a_D,b_D)=(1,0)$; every threshold gives $10$, none gives $01$, and $D inter U=emptyset$. The unrestricted bound needs the positive part: with $n=2,k=1$, the two singleton labels and $x=y={1}$, the contained type has $p=2$ and $b_D-a_D+1\/p=-1\/2$.

== A bound in terms of the number of types per label

*Theorem 11 (incidence types).* If each label contains at most $w >= 1$ types, the colour can be learned deterministically in
$ O((w^2+q)b_d^2 + w q b_d) $
bits. On the full layers, for worst-case public-coin cost $R$ with pointwise error at most $1\/3$ on the promise, and for any real rank-$r$ matrix on _all_ pairs of layer inputs, bounded in $[0,1]$ everywhere and within $1\/3$ of $c(Z)$ on the promise,
$ q = O(min{1+R, log^2 (2+r)}). $
The comparisons do not require a bound on the number of types, or that matrix entries depend only on the intersection.

_Proof of the protocol._ The $p$ types form a disjoint dictionary with exact covers, $h=1$, $P <= w$ and $p <= d w$. If $p=0$ the answer is trivial. If $w>d$, Alice sends her $d$ label containment bits; Bob finds the largest jointly contained label and returns its colour. This takes $d+1$ bits because the listed truth contains every jointly contained label. Otherwise $ell=O(b_d)$.

Use just the scale search of Theorem 9, at cost $O(w^2 b_d^2)$. When $u=0$ take the empty core. Otherwise on the fine sublist of types of size at least $lambda\/(16w q)$ use Lemma 15 with the $N=p$ common thresholds of @type-sign. At every threshold the $10$ positions are precisely the contained tested types, at most $w$. By disjointness and @type-sign the mean $01$ count is at most $16w q u\/lambda + 1 <= 16w q + 1$. Thus $O(ell^2+w q ell)$ bits recover the same union as in Theorem 9. It satisfies @layer-core, so Theorem 8 finishes. $square$

== Comparing with public coins and bounded rank

_Proof of the comparisons._ If $B=0$ both are immediate. Otherwise take a layer packing of order $b=B$ with core $A$ and colours $c_i=c(S_i)$. Outside the core and all petals choose two disjoint private pools of size $k-|A|$ each. They fit since
$ |A| + sum_i |S_i without A| + 2(k-|A|) <= 2k+g=n. $
Map each player's $2b$ bits to $A$ together with the petals at that player's one bits, filled to size $k$ from that player's pool in fixed order. The other packing constraint ensures that the union before filling has size at most $k$. The pools do not affect intersections. Thus, as in Lemma 11, exactly one shared one at $i$ gives intersection $S_i$, even for an empty petal. Neither map need be injective.

For public coins, compose with these maps and append the designated player's output bit. The resulting tree for each coin outcome has depth at most $R+1$ and rectangle transcripts on the bit inputs. These are exactly the hypotheses of the argument in Section 5.4 after the embedding: the disjoint baseline requires no correctness, and forcing $11$ at one index forces the corresponding promised colour. Writing $p_*$ for the baseline probability of output one and $p_i$ for that under the forcing, the same information and cut-and-paste calculation gives
$ b\/18 <= sum_i (p_i-p_*)^2 <= 25 ln 2 dot (R+1). $

For rank, pull the given matrix back by the two maps. Selecting rows and columns with repetitions preserves the range and cannot raise rank. Consequently the proof in Section 5.5 applies to this pulled-back matrix $M'$: the product laws there are on bit inputs, and only the laws forcing one shared one use promise accuracy. Global boundedness controls both the weighted Frobenius norm and the expectations on the truncation interval. In the difference of the two derivatives, balance cancels the common baseline, not the signed fluctuation. The latter still has absolute contribution at most $2 sqrt(b)\/3$, since the signed sum of independent $00$ indicators has variance $4b\/9$. Thus, with $m=2 ceil(log(2+r))+5$,
$ b\/9 - 2 sqrt(b)\/3 <= 12m^2+2, quad b <= 216m^2+72. $
Adding one gives the stated comparisons. Both embeddings use the full layers for the private extensions; arbitrary restrictions need not admit them. $square$

= Exact fractional dictionary covers

Return to the dictionary of Section 8.2. Disjointness of the blocks is no longer required. Instead of finding all contained blocks, we repeatedly find one large contained block and add it to the public core.

*Theorem 12 (fractional covers).* Suppose every label $S$ admits nonnegative weights $alpha_C$ supported on blocks $C subset.eq S$ with $sum_C alpha_C <= w$, $w >= 1$, and $sum_(C : e in C) alpha_C >= 1$ for every $e in S$. Then the colour can be learned deterministically in
$ O(h^2 w^3 ell^3 + h w^2 q ell + h w^2 log(2q) ell^2 + q b_d^2) $
bits. There is no uncovered tail and no label frequency bound. The protocol does not need to know the weights for the true label.

_Residual invariant._ Start with $T=emptyset$. Delete the publicly known $T subset.eq Z$ from the universe, both inputs and each block, dropping empty blocks but retaining separate names for duplicates. Use the original $p$ for all communication bounds. The residual layers have parameters $n-|T|, k-|T|$, gap $a=g+|T|$, truth $Z'=Z without T$ of size $m$, and the same set $U$ missed by both players. Thus $u=a+m$ stays fixed. The original cover restricts to a cover on residual blocks and frequency is still at most $h$. Let $M$ be the largest size of a residual block contained in $Z'$, or zero if none exists. By coverage,
$ m <= sum_C alpha_C |C| <= w M. $ <residual-cover>
Unless stated otherwise all blocks, inputs and scores are now residual. Enlarging $T$ by truth points cannot decrease $a$ or increase $M$: a block contained after deletion had only truth points deleted, so was contained before. We seek $2q m <= a$.

== Coarse decisions and witnesses

At threshold $L>0$, consider the list of blocks of size at least $L$. Repeatedly remove as one batch every remaining $C$ satisfying
$ sum_(D " remaining") |C inter D|\/|D| <= 2h, $
including the self term. The total over $C$ is at most $h$ times the remaining count, by counting the occurrences of each point of each $D$. At least half are removed each time, giving $O(ell)$ batches. Scan in _reverse_ removal order, stopping at the first hit; an empty list gives no immediately.

Until a hit, all previously scanned batches have been certified free of contained blocks. A block $C$ of the hidden cover with $|C| >= L$ must therefore lie in the current batch or one still to be scanned. Each current test $D$ was still present when $C$ was removed. Thus the sum of $|C inter D|\/|D|$ over this batch is at most $2h$. For a smaller cover block the same sum is at most $h |C|\/L <= h$ by frequency. Multiplying by cover weights and summing gives
$ z^+ <= sum_D |Z' inter D|\/|D| <= 2h w. $
This is a bound for the current batch given the absence of earlier hits, not a simultaneous bound for arbitrary batches.

To decide $M >= L$, a negative answer would imply $m < w L$ by @residual-cover, so $z^- <= h(a\/L+w)$. Apply the decision shortcut of Section 8.2 with this budget and $P_0=2h w$. A shortcut ends the decision with yes; otherwise verify all contained blocks in the batch by recovery. A hit gives yes and exhaustion gives no. Thus the absence invariant is maintained. When already guaranteed $L <= M <= 2L$, rescan _without_ the shortcut, using $z^- <= h(a\/L+2w)$ unconditionally. The first hit now gives an actual name. Each scan costs $O(h^2(w+a\/L)^2 ell^2)$ bits by Lemma 13 and the batch count.

When $a=0$, binary search the distinct positive residual sizes for the largest passing threshold, with default $M=0$. If $M=0$ then $m=0$ by @residual-cover and we stop. When $a>0$, first decide at $a\/w$. If this fails, enter the fine procedure below; if it succeeds, binary search only sizes at least $a\/w$ to obtain $M$. In either successful case rescan at $L=M$ for a witness and add its entire residual block to $T$, then repeat the coarse procedure.

All these scans have $a\/L <= w$; there are $O(ell)$ per iteration including the witness scan. A success removes $M >= u\/(2w)$ points, since $a <= w M$ and $m <= w M$. Such a success requires $u>0$, and at most $|Z| <= u$ points can be removed in total. Thus at most $2w$ successes and one final nonsuccess cost $O(h^2 w^3 ell^3)$ bits.

== A fine call under a known upper bound

After coarse failure $a>0$ and $M<a\/w$. For now take any $L>0$ with $M<2L$. Test _all_ residual blocks $D$ of size at least $L$ together, returning no on an empty list. By @residual-cover, $m < 2w L$, whence
$ sum_D |U inter D|\/|D| <= K_0 = h(a\/L+2w). $ <fine-negative>

Partition points by their incidence in _all_ current residual blocks. Each type is wholly inside or wholly outside $Z'$: every truth point belongs to some contained block by coverage, and that block contains its whole type. Each incidence set has at most $h$ indices, giving at most $(p+1)^h$ types by listing sorted indices with zero padding.

_Choosing one type per block._ For each tested $D$ select one nonempty type $t subset.eq D$. We construct a public distribution of simultaneous selections with marginals $x_(D t) = |t|\/|D|$. In _each_ tuple, for _every_ residual block $C$ of size $<2L$, at most $4h$ positions $D$ will select a type inside $C$. Indeed, the initial expected number of these hits is
$ sum_D sum_(t subset.eq D inter C) x_(D t) = sum_D |D inter C|\/|D| <= h |C|\/L <= 2h. $ <fine-hits>

Vary these entries in the unit box, preserving row sums one and fixing integral entries permanently. With $f>0$ fractional entries, retain the equation for each affected row and preserve the hit sum for each small $C$ having more than $2h$ participating fractional entries. There are at most $f\/2$ affected rows since an integral row sum precludes just one fractional entry. Each variable participates in at most $h$ hit sums because its nonempty type belongs to at most $h$ blocks. Thus fewer than $f\/2$ hit equations are retained. By elimination there is a nonzero rational direction on the fractional entries annihilating all retained equations. Move along this line to both endpoints in the box. The current point lies strictly between them and each endpoint fixes at least one more entry. Split with the two positive weights giving the current point as their mean. Repeat on both branches; the fractional count strictly decreases and all data remain rational.

The resulting finite distribution on integral rows preserves the original marginals by averaging. Once a hit equation ceases to be retained it has at most $2h$ movable entries and cannot regain any. Its sum can increase by at most $2h$ in total from then on, including for equations small from the outset. Together with @fine-hits this proves the per-tuple $4h$ bound. Every hidden cover block has size at most $M<2L$. In each tuple at most $4h w$ selected positions are inside $Z'$: each such type is covered to weight at least one, so sum the hits against the cover weights. Repeated selections count separately.

_A short uniform list._ There are at most $v=p(p+1)^h$ variables. Reduce the distribution to $s <= v+1$ support tuples without changing its mean. If there are more, the tuple vectors with an appended one are linearly dependent. Adjust their positive weights along a nonzero dependence until some weight first vanishes; the dependence has both signs and preserves the mean and total weight. Iterate. Now round the $s$ weights to multiples of $1\/(p s)$ by flooring after multiplication by $p s$ and distributing the integer deficit one unit each to the largest fractional remainders. The deficit is less than $s$; each weight changes by at most $1\/(p s)$, so the sum of absolute changes is at most $1\/p$. The mean of any count in $[0,p]$ changes by at most one. Every retained tuple still satisfies the pointwise hit bound.

Use the resulting $p s$ copies of tuples, each with all $p$ common thresholds $j\/p$ of @type-sign, as a uniform list of length $p^2 s$. Thus $H=O(h ell)$ in Lemma 15, including $p=1$. At position $D$ use the private bits for its _selected type_, not for $D$. At every choice $n_(10) <= 4h w$. Before weight rounding, the expected $01$ count is at most $K_0+1$: averaging @type-sign at each $D$ with marginals $|t|\/|D|$ gives at most $|D inter U|\/|D|+1\/p$, and @fine-negative applies. Rounding raises the mean by at most one, so take $K_1=K_0+2$.

Lemma 15 reports all $10$ positions at a chosen leaf. Jointly test _whole-block_ containment of the corresponding $D$'s, sending both bits for each. Every contained $D$ has a contained selected type at every tuple and threshold, and a partial hit on a noncontained $D$ cannot survive the check. This decides $M >= L$ exactly and supplies a public witness on success. The call costs
$ O(h ell^2 + h(w+a\/L) ell) $ <fine-cost>
bits.

== Scheduling the fine calls

Let $J=ceil(log(2q))$. In bins $i=1,dots,J$ use threshold $L_i=a\/(w 2^i)$, recomputed at the current $a$. Coarse failure gives $M<2L_1$. On success add the whole returned residual block to $T$ and _stay at the same bin_. Since $M$ cannot increase and $a$ cannot decrease, $M<2L_i$ still holds. On failure $M<L_i$, so advance to $i+1$ with the required upper bound. No earlier failure needs retesting. Failure at $J$ gives $m <= w M < a\/2^J <= a\/(2q)$, proving @layer-core.

At entry to bin $i$ write $a_0,M_0$ for the values there. If $M_0=0$ no success is possible. Otherwise $M_0<2a_0\/(w 2^i)$, and each success in that bin removes at least
$ a\/(w 2^i) >= a_0\/(w 2^i) > M_0\/2 $
points. The mass on entry is at most $w M_0$ by @residual-cover. Thus there are at most $2w$ successes per bin and at most one failure. This proves termination and, using @fine-cost, $2^J < 4q$ and $J=O(log(2q))$, bounds the fine cost by
$ O(sum_(i=1)^J w (h ell^2 + h w 2^i ell)) subset.eq O(h w^2 log(2q) ell^2 + h w^2 q ell), $
since $w >= 1$. Empty residual dictionaries require no selections: @residual-cover already forces $m=0$. On any termination apply Theorem 8 on the original layers with the accumulated $T$. Adding the coarse, fine and finishing costs proves Theorem 12. $square$

These bounds charge communication, not the time to discover an unspecified dictionary or to construct a public schedule. The parameters count points, listed intersections and dictionary blocks. No decision-time or circuit lower bound follows from these protocols.

= Fractional covers with one fine pass

In Theorem 12 a decision about the maximum contained size may require a scan of many batches, and the fine calls search several size ranges. We now avoid both searches for exact sizes. Keep the dictionary, $h,w,p,ell$ and the residual notation of Section 10.

*Theorem 13 (weighted search and conditioned selection).* Under the hypotheses of Theorem 12:

+ Both players can learn a public $T subset.eq Z$ with $T=Z$ or $|Z without T| < g+|T|$ in $O(h^2 w^3 ell^2)$ bits.
+ Both can learn the colour deterministically in
  $ O(h^2 w^3 ell^2 + h q w ell + q b_d^2) $
  bits. For bounded $h,w$ this gives $O(q b_d^2)$ independently of the supplied dictionary size.

Here and in Sections 12–14 the full-layer comparisons of Theorem 11 apply to the original $q$. Neither a randomized protocol nor an approximating matrix is needed to run the deterministic protocol.

== Finding adjacent thresholds

_Proof of the first assertion._ Start at $T=emptyset$. For the analysis fix _one_ cover of $Z$ by original names, with weights $alpha_C$, zero on unused names. Each round deletes $T$ as in Section 10; write $x',y'$ for the residual inputs. The surviving weights still cover $Z'$, and @residual-cover holds. In particular, an empty residual dictionary certifies $T=Z$. Neither the weights nor $m,M,u$ need be known.

List the distinct positive residual sizes at least $a\/w$, including also $a\/w$ itself if positive, in increasing order without ties. At such a threshold $L$ test blocks of size at least $L$. On residual points define
$ v_e = max_(D : e in D, med |D| >= L) 1\/|D|, quad v(E)=sum_(e in E) v_e, quad B_v=v(Z'), quad N_v=v(U), $
with empty maximum zero. Each tested block has measure at least one. Each point has weight at most $1\/L$, and the total measure is at most $p$ by replacing maxima by sums. We have
$ N_v-B_v = v([n] without T)-v(x')-v(y'). $
Alice sends $ceil(v(x'))$ in $O(ell)$ bits. Substitution gives Bob a lower estimate short by less than one. He signals a _shortcut_ exactly when the estimate is strictly greater than $2w$. If $M <= L$, then $u=a+m <= w L + w M <= 2w L$ by @residual-cover, so $N_v <= 2w$. Thus a shortcut implies $M>L$ strictly. Without a shortcut we know only
$ N_v <= B_v+2w+1. $ <weighted-missing>

Add a lower sentinel declared a shortcut, with no implication about $M$, and an upper sentinel at infinity declared a nonshortcut, with no tests and zero measure. Starting with these endpoints, query the middle index and replace the endpoint with the same answer until the endpoints are adjacent. This needs no monotonicity: the two answers persist and the interval halves up to rounding. At most $p+1$ real thresholds give cost $O(ell^2)$. Freeze the measure at the _upper_ endpoint, which satisfies @weighted-missing even at the sentinel.

== Verifying blocks and charging progress

For every surviving name, tested or not, Alice computes $a_C'=v(C inter x')$ and Bob computes $b_C'=v(C without y')$. Counting each point at most $h$ times gives
$ z_C = a_C'-b_C' = v(C inter Z')-v(C inter U), quad sum_C (z_C)_+ <= h B_v, $
$ norm(z)_1 <= h(B_v+N_v) <= h(2B_v+2w+1). $ <weighted-score>
A contained block scores $v(C)$.

For public $s_0>0$ with $norm(z)_1 <= s_0 K$, $K >= 1$, Bob can estimate every score to error strictly less than $s_0\/8$ for $O(K^2 ell)$ bits. Indeed apply the proof of Lemma 13 to the two vectors divided by $s_0$, padding by zeros. Their entries lie in $[0,p\/s_0]$ rather than necessarily in $[0,1]$. The centres in that proof use only the difference, and the floor errors are independent of the operands. Hence the same difference set $E$ works. Enlarge the integer box for the colouring to coordinate bound $ceil(16p^2\/s_0)+16p$; the degree bound $|E|^2$ and decoding argument are unchanged. Multiply the estimates by $s_0$.

Maintain $B_v <= G$, initially $G=p$. While $G>4w$, take $s_0=G\/(4w)$ and $K=16h w$, sufficient by @weighted-score since $4h w(2+(2w+1)\/G) <= 16h w$. Bob reports all estimates at least $3G\/(32w)$. The error is less than $G\/(32w)$, so every contained block of measure at least $G\/(8w)$ is reported. Every report scores more than $G\/(16w)$, so there are at most $16h w$ by the positive sum bound. Jointly verify containment of each reported block and let $V$ be the union of the verified blocks. Compare the measure of this _union_, not the sum of overlapping measures, with $G\/4$.

+ If $v(V)<G\/4$, every truth point outside $V$ is covered to weight one by unreported names of positive weight, each of measure below $G\/(8w)$. Hence $B_v <= v(V)+w G\/(8w)<G\/2$. Halve $G$ without changing the measure.
+ Otherwise $B_v >= G\/4$. Let $gamma$ be the sum of the fixed weights of verified names. Integrate the cover against $v$: each verified block has measure at most $B_v$ and the remaining positive-weight terms contribute at most $G\/8$. Thus $B_v <= gamma B_v+G\/8$, giving $gamma >= 1\/2$. Add $V$ to $T$ and restart the round. All verified names disappear permanently, even when residual blocks coincide. These charges to the original cover sum to at most $w$, so this happens at most $2w$ times.

On reaching $G <= 4w$, take $s_0=1$, $K=12h w$ by @weighted-score. Bob reports _tested_ names with estimates at least $3\/4$. This includes every contained tested block, and each report scores more than $1\/2$, giving at most $2h B_v <= 8h w$ reports. Joint verification now gives exactly the contained tested blocks.

If any pass, the largest passing size is $M$, since the test includes all blocks at least as large. Add one such maximum block to $T$ and restart. Now $a <= w M$ and $m <= w M$, so this adds at least $u\/(2w)$ points with $u>0$. Since $u$ is invariant and all additions are disjoint subsets of $Z$, of total size at most $u$, there are at most $2w$ such restarts, separately from the cover charges.

If none pass, $M$ lies strictly below the upper endpoint. A real lower endpoint $L$ would imply $M>L >= a\/w$, making $M$ a listed size strictly between adjacent endpoints. So the lower endpoint is the sentinel. If $a>0$, the first threshold is $a\/w$ and $m <= w M < a$. If $a=0$, every positive size was listed, so $M=0$ and $T=Z$. This includes the case of no real thresholds.

Each round costs $O(ell^2)$ bits for bisection and at most $O(ell)$ estimates of the score vector at $O(h^2 w^2 ell)$ bits each, including reports and verification. There is no score recovery inside bisection. With at most $4w$ restarts and one terminal round this proves the first assertion. $square$

== Conditioning on all candidate labels

_Proof of the second assertion._ Branch only on the public $a$. If $a=0$ the first assertion forces $T=Z$ and gives the colour. Otherwise $m<a$ even if $T=Z$; use the following pass without testing equality. Test all residual blocks $D$ of size at least $L=a\/(2q w)$. If $V$ is the union of the contained tested blocks, points of $Z' without V$ are covered by blocks of size below $L$, so
$ |Z' without V| <= w L = a\/(2q). $
Thus $T union V$ satisfies @layer-core. An empty test list already gives $V=emptyset$.

For nonempty tests, partition points according to _all_ incident residual names as in Section 10.2. There are at most $(p+1)^h$ types. Keep as candidates $S'=S without T$ for labels containing $T$ with $|S'| <= a$. This includes $Z'$. Each type lies wholly inside or wholly outside each candidate: a point inside is covered by a contained residual block, which includes its whole type.

Independently at each tested position $D$ choose a nonempty type $t_D subset.eq D$ with probability $|t_D|\/|D|$. For a fixed candidate let $W$ count positions choosing a type inside it, with repetitions. Its mean is
$ mu = sum_D |D inter S'|\/|D| <= h |S'|\/L <= 2h q w. $
By independence $op("E") 2^W = product_D (1+Pr[t_D subset.eq S']) <= exp(mu)$. For $P_1=4h q w+b_d$ the probability of $W>P_1$ is at most $exp(2h q w) 2^(-P_1) <= 1\/(2d)$, since $2 < 4 ln 2$. Condition on every candidate satisfying this cap, a public event of probability at least one half. For any legal $U$, the nonnegative sum
$ W_U = sum_D |t_D inter U|\/|t_D| $
had mean $sum_D |D inter U|\/|D| <= h u\/L$ before conditioning, so its conditional mean is at most $2h u\/L <= 8h q w$ as $u=a+m<2a$. We do not condition on $U$.

Apply the short uniform list argument of Section 10.2 to the _conditional_ position/type indicators, of dimension at most $p(p+1)^h$. The affine elimination preserves every mean $W_U$ simultaneously by linearity, not necessarily the original unconditioned marginals. With $s <= p(p+1)^h+1$ retained tuples, rounding to $p s$ copies changes the mean by at most one since $0 <= W_U <= p$. Every retained tuple still obeys all caps.

Pair each copy with all $p$ common thresholds of @type-sign. Use the bits there for the selected type at each position. At every choice $n_(10) <= P_1$, since only true types give $10$. The mean of $n_(01)$ is at most $8h q w+2$, allowing one each for rounding and threshold discretization. In Lemma 15, $N=p^2 s$ gives $H=O(h ell)$ with $h <= p$. At the selected choice jointly verify the _whole blocks_ at all reported positions. Each contained tested block always gives $10$ and all other hits fail verification. Thus the players learn $V$ for
$ O(h ell^2+(h q w+b_d) ell) $
bits. Add the first assertion and Theorem 8, using $2b_d ell <= b_d^2+ell^2$.

Finally, for bounded $h,w$, choose a public cover of each label and keep only its names of weight at least $1\/h$. At each covered point some incident weight reaches this threshold. At most $h w$ names remain per label. Take the union dictionary with at most $d h w$ names, frequency at most $h$, and _unit_ weights on each label's selected names, with new bound $h w$. If no names remain only the empty label is possible. Otherwise the new logarithmic size is $O(b_d)$, proving the last claim. $square$

= Separating opposite colours

Assume $1 <= k <= n\/2$. We now dispense with covers. Call two labels $S,T$ _far_ if they have opposite colours and
$ 2q max(|S without T|, |T without S|) > g+|S inter T|. $ <far-pair>
The aim is to remove at least one member of each such pair without removing $Z$.

== A sufficient separation condition

Give finitely many public probability measures $mu_i$ on $[n]$ nonnegative masses $lambda_i$. The _role_ of a label $S$ at $i$ is zero, partial or strong according as $mu_i(S)=0$, $0<mu_i(S)<3\/4$ or $mu_i(S) >= 3\/4$. A measure touches a label if its role is nonzero. Let $p$ now count distinct role vectors across the $d$ labels among measures of positive mass.

*Theorem 14 (separation).* For fixed $c >= 1$ suppose $Lambda=sum_i lambda_i <= (2d)^c$. Suppose each far pair has total mass at least one of measures strong on one member and zero on the other, in either orientation. For some $J >= 1$ assume
$ sum_(i : mu_i(S)>0) lambda_i <= J quad "for each label", quad sum_i lambda_i mu_i(U) <= J quad "for each legal pair". $
Both players can learn the colour deterministically in
$ O_c((J+q)b_d^2 + log(2+p)b_d) $
bits. On private restrictions the second load bound need hold only there, with the original $q$. If the role vectors encoded by touched and strong labels have VC dimension $v$, then $log(2+p)=O(1+v b_d)$.

_Proof._ First consider any public sublist containing $Z$ but no far pair. We claim that the phases of Theorem 8 work starting each phase at the empty set, _without_ its initial size filter. The only use of that filter was to rule out $q$ labels of each colour containing the current core $A$, with disjoint petals and all labels contained in $x$. For such a collection, pair each indexed label with any opposite member. Their intersection is exactly $A$, including for repeated empty petals. Since they are not far, each petal has size at most $(g+|A|)\/(2q)$. Summation gives the second layer budget, and disjointness inside $x without A$ gives the first. This contradicts the original $q$ and remains impossible on every sublist. Thus the failed request in Theorem 8 still occurs by request $2q$, including when $q$ copies of $A$ supply one colour. The same containment tests, reports and frequency reductions finish in $O(q b_d^2)$ bits. This covers in particular the case of no far pair initially.

Otherwise $Lambda >= 1$. Discard zero masses and combine each class with identical role vector into its mass-weighted mixture, adding masses. Each role interval is convex, so all roles persist. This preserves both the separation and touch masses and the weighted sum for every $U$. There are now $p <= 3^d$ measures.

_Preserving simultaneous separations._ Put $L=64 ceil(b_d)$ and $m=ceil(Lambda L)$. Draw a list of $m$ independent indices with probabilities $lambda_i\/Lambda$. A given far pair fails to be separated at any position with probability at most $(1-1\/Lambda)^m <= exp(-L)$. For a label the number $W$ of touched positions has mean at most $m J\/Lambda <= 2J L$. As in Section 11.3,
$ Pr[W>8J L] <= exp(2J L) 2^(-8J L) <= 2^(-4J L). $
The probability of any failed separation or cap is at most
$ d^2 exp(-L)+d 2^(-4J L) <= d^2 (2d)^(-64)+d (2d)^(-256) < 1\/2. $
Condition on simultaneous success. For any legal $U$ the sum of $mu_i(U)$ over the sampled positions had expectation at most $m J\/Lambda <= 2J L$ and hence now has expectation at most $4J L$. This is the only step requiring the load bound on legal pairs.

Use the short uniform list argument of Section 10.2 on the count vector in $RR^p$ of indices in a successful list. The sum for every $U$ is linear in this vector and lies in $[0,m]$. Retain $s <= p+1$ lists and round their probabilities to multiples of $1\/(m s)$, giving $m s$ copies with mean sum at most $4J L+1$. Each copy is an entire successful list in public order; sampling positions anew from the mean counts would not preserve separation.

_From roles to bits._ Pair each copy with all common thresholds $t_j=(1+j\/m)\/3$, $1 <= j <= m$. At a position with measure $mu$ take bits $[a >= t_j]$, $[b >= t_j]$ for $a=mu(x)$ and $b=1-mu(y)$. A strong role for $Z$ gives $a >= 3\/4$, $b <= 1\/4$, hence $10$ throughout the grid. Since $b-a=mu(U)-mu(Z)$, a zero role precludes $10$. Partial roles need not decide the outcome. Thus $n_(10) <= 8J L$ at every choice. The fraction giving $01$ counts grid points in $(a,b]$ and is at most $3(b-a)_+ + 1\/m <= 3mu(U)+1\/m$ by spacing. Summing and averaging gives mean $n_(01) <= 12J L+4$.

Use the proof of Lemma 15 on $m$ positions and $N=m^2 s$ choices. With $F=max(1,ceil(log N))$, before simplifying the cost of a rounded mean that proof gives
$ O(F log(2m F)+(1+K_1+P_1)log(2m)) $
bits without a restriction on $F$: only the bisection messages use the precision $1\/(4F)$. Here $P_1=8J L$, $K_1=12J L+4$. Since $m <= 2(2d)^c L$, we have $log(2m)=O_c(b_d)$ and $F=O_c(b_d+log(2+p))$. Even if $p$ is exponential, $p <= 3^d$ gives $F=O_c(d)$, so $log(2m F)=O_c(b_d)$. The report therefore costs $O_c(J b_d^2+log(2+p)b_d)$ bits including selection.

Discard labels with a zero role at a reported position or a strong role at an unreported position of the chosen list. The truth survives. Each far pair has a strong/zero position and either report status eliminates one member. The first paragraph of the proof now finishes.

_Support size._ Encode each vector as a subset of $2d$ names, one copy for touched labels and one for strong labels. This is injective. For a nonempty family on $N$ names let $v$ be the maximum size of a set on which all traces occur. Its size is at most $sum_(i=0)^v binom(N,i)$: split by the last name and project it away. The size is the sum of the sizes of the union and intersection of the two projected families. The union has dimension at most $v$; a set shattered by the intersection extends to one shattered with the last name, so the intersection has dimension at most $v-1$ and is empty for $v=0$. Induction from $N=0$ and Pascal's identity give the bound, with empty families contributing zero. Encoding subsets of size at most $v$ by sorted indices padded with zeros gives $p <= (2d+1)^v$, as claimed. Empty support satisfies the logarithmic bound trivially. $square$

== A window of augmented sizes

*Theorem 15 (window).* On the full layers suppose all positive values $g+|S|$ over listed labels are within a factor $rho >= 1$ of one another. Let $p$ count distinct nonempty sets of label indices containing a physical point, and put $H=min(1+R,log^2(2+r))$ with $R,r$ as in Theorem 11. Both players can learn the colour deterministically in
$ O(rho H b_d^2 + log(2+p)b_d) $
bits. For bounded $rho$ and $p <= (2d)^(O(H))$ this is $O(H b_d^2)$, in particular for bounded $rho$ and $n$ polynomial in $d$.

_Proof._ The empty-only list is trivial. For $rho>d$ use the $d+1$ bits of direct containment from Theorem 11, sufficient even with $q$ in place of $H$. Otherwise let $s$ be the minimum positive augmented size. Group points into the $p$ nonempty incidence types of Section 9, omitting points in no label. Give the uniform measure on each class $C$ mass
$ lambda_C=(2q+1)|C|\/s. $
Every touched role is strong and the role vectors are distinct. Since $q <= d+1$ by the distinct nonempty petals in a packing,
$ Lambda <= (2q+1) sum_S |S|\/s <= (2q+1)d rho <= (2d+3)d^2 <= (2d)^3. $
The touched mass of $S$ is $(2q+1)|S|\/s <= (2q+1)rho$. The weighted sum for $U$ is at most $(2q+1)|U|\/s <= (2q+1)rho$ since $|U|=g+|Z|$, including zero when $g=0$ and $Z=emptyset$.

For a far pair let $A=S inter T$ and $D=max(|S without T|,|T without S|)>0$. The label with larger petal has positive augmented size, so
$ s <= g+|A|+D < (2q+1)D. $
It is the label, not the possibly unlisted core, that supplies the first inequality. The larger petal is a union of classes strong on that label and zero on the other. Their mass $(2q+1)D\/s$ exceeds one. Theorem 14 with $c=3$ and $J=(2q+1)rho$ gives $O(rho q b_d^2+log(2+p)b_d)$ bits. Apply Theorem 11 to $q$ on the full layers and use $p <= n$ for the last assertion. $square$

= Selecting a comparison and charging disjoint petals

In Section 12 the number of choices enters the cost of selection through a sequence of rounded messages. We first pay only once for the logarithm of this number. We then allow a measure to witness a far pair even when it touches _both_ labels. Such a pair may survive the report, but many disjoint pairs cannot all use the same witness.

== Selection by a monotone threshold

*Lemma 16 (signed selection).* In the setting of Lemma 15 let $m >= 1$ be the length of each string, padding with zero pairs if necessary. Suppose that on every promised input $n_(10) <= P_1$ at each choice and the uniform mean of $n_(01)$ is at most $K_1$, for public $P_1,K_1 >= 0$. For arbitrary $N >= 1$ both players can deterministically learn a choice and all its $10$ positions in
$ O(log(2N)+(1+P_1+K_1)log(2m)) $
bits. No bound on the largest $n_(01)$ other than the string length is needed.

_Proof._ Cap both bounds at $m$. Let $a_i,b_i$ be the private Hamming weights at choice $i$, Alice's first, and set $c_0=ceil(K_1)+1$. In block $i$ of width $m+c_0$ Alice writes $a_i+c_0$ initial ones and Bob writes $b_i$ initial ones; both complete the block with zeros. Use the same block order and the same starting position in each block. Since $b_i-a_i=n_(01)(i)-n_(10)(i)$, the concatenation of length $M=N(m+c_0)$ has weight advantage at least $N(c_0-K_1)>0$ for Alice. Bob sends $B_0=sum_i b_i$ in $ceil(log(N m+1))$ bits. The threshold of weight at least $j=B_0+1$ now accepts Alice's word and rejects Bob's.

_Depth of the threshold._ Append $M-j$ ones and $j-1$ zeros, reducing the test to majority on $ell=2M-1$ bits. We give the depth argument using Valiant's random majority construction \[16\]. Independently label the leaves of a complete ternary majority tree by uniform input coordinates, with replacement. For a fixed input the chance that a leaf agrees with the correct answer is at least $1\/2+1\/(2ell)$. The three subtrees use independent draws, so each level maps correctness probability $z$ to $3z^2-2z^3$. The bias $t=z-1\/2$ becomes $(3\/2-2t^2)t$, at least $11t\/8$ up to bias $1\/4$ and never decreasing for $0 <= t <= 1\/2$. After $ceil(ln(ell)\/ln(11\/8))$ levels the error $w$ is therefore at most $1\/4$. Each subsequent level gives $w' <= 3w^2$. After another $h=ceil(log(3ell))$ levels,
$ 3w_"end" <= (3\/4)^(2^h) <= (27\/64)^ell < 2^(-ell). $
A union bound over all $2^ell$ inputs fixes a single correct tree. A ternary majority is the OR of three pairwise ANDs, of binary monotone depth at most three. Thus the threshold has a public monotone formula of depth $O(log(2M))$.

_Descent._ Follow the monotone Karchmer–Wigderson protocol \[17\], maintaining a node true for Alice and false for Bob. At an OR Alice sends a bit choosing a true child; both children are false for Bob. At an AND Bob chooses a false child; both are true for Alice. The leaf cannot be common padding. Its coordinate gives both the choice $i$ and an offset strictly above $b_i$ and at most $a_i+c_0$, by alignment of the initial ones. In the _original_ strings the distance is consequently
$ b_i-a_i+2n_(10)(i) <= ceil(K_1)+2P_1. $
The extra one in $c_0$ prevents a tie even for integral $K_1$.

As in Lemma 15, take $t=min(m,ceil(ceil(K_1)+2P_1))$. Colour the graph joining distinct words at distance at most $2t$ greedily with at most $(m+1)^(2t)$ colours, by the bound on a closed neighbourhood. Alice sends her colour; Bob decodes uniquely within distance $t$ of his word and sends the sorted $10$ positions and a stop. This costs $O((1+K_1+P_1)log(2m))$ bits, including the case $t=0$. Since $M <= 3N m$, the initial message and descent give the claimed total. $square$

== Measures with local overlap

Keep $1 <= k <= n\/2$ and the definition @far-pair. Fix $c >= 1$ and $0 < delta <= 1$. A probe is a public probability measure $mu_i$ on $[n]$ with mass $lambda_i>0$ and a nonempty family $cal(F)_i subset.eq cal(F)$ of _marked_ labels. Require
$ mu_i(S inter T) >= delta quad (S,T in cal(F)_i), $
including $S=T$. A probe _touches_ $S$ when $mu_i(S)>0$. Its flag for an ordered pair $(S,T)$ is set when
$ S in cal(F)_i quad "and" quad mu_i(S without T) >= delta. $
It witnesses an unordered pair if either flag is set, counting the probe only once. Here $p$ counts the distinct vectors of touches, marks and all ordered flags among the probes. These are not the three roles of Theorem 14.

*Theorem 16 (local overlap).* Suppose a finite family of such probes has total mass $Lambda <= (2d)^c$ and every far pair has witnessing mass at least one. Let $J >= 1$ satisfy
$ sum_(i : mu_i(S)>0) lambda_i <= J quad (S in cal(F)), quad sum_i lambda_i mu_i(U) <= J quad "on every legal pair". $
Both players can learn the colour deterministically in
$ O_(c,delta)((q+J)b_d^2+log(2+p)) $
bits. The second load need only hold on the allowed inputs. On full layers $q=O(H)$ for $H=min(1+R,log^2(2+r))$ as in Theorem 15.

_Proof._ If there are no far pairs, the first paragraph of the proof of Theorem 14 suffices, even with no probes. Otherwise $Lambda >= 1$. Merge probes with identical vectors by summing masses and taking the mass-weighted average of the measures. The marks agree; the marked intersection inequalities persist. For each marked first endpoint the difference masses stay on their common side of the cutoff $delta$, while unmarked first endpoints never set a flag. Zero and positive masses on each label remain so. Hence both loads and all witnessing masses are preserved. Use the following function of each _merged_ measure:
$ f_i(W)=min(1,min_(T in cal(F)_i) mu_i(W inter T)\/delta). $
It is increasing and $f_i(E)-f_i(D) <= mu_i(E without D)\/delta$, since the inequality holds for each term, including the constant. Take $a=f_i(x)$ and $b=f_i([n] without y)$. If $Z$ is marked then $a=1$ by the overlap condition and $b=0$ by the term $T=Z$. If $Z$ is untouched then $a <= b$ since $x without ([n] without y)=Z$. In all cases $(b-a)_+ <= mu_i(U)\/delta$.

_A list with many witnesses._ Put $L=64 ceil(b_d)$ and $m=ceil(Lambda L) <= 2Lambda L$. Draw $m$ independent probes with probabilities $lambda_i\/Lambda$. The witness count $W$ of any fixed far pair has mean at least $L$. Multiplying the factors $1-Pr["witness"]\/2$ gives $op("E") 2^(-W) <= exp(-op("E") W\/2)$, so
$ Pr[W<L\/2] <= 2^(L\/2) exp(-L\/2) <= exp(-L\/8). $
As in Theorem 14, the touch count of each label has mean at most $2J L$ and exceeds $8J L$ with probability at most $2^(-4J L)$. Condition on all witness lower bounds and touch caps holding. The failure probability is at most $d^2(2d)^(-8)+d(2d)^(-256)<1\/2$. For each legal $U$ the expected sum of $mu_i(U)$ over the positions was at most $2J L$, so the conditional mean is at most $4J L$. No test involving a private $U$ enters the conditioning.

Use the short uniform list of Section 10.2 on the _conditional_ count vectors of the $p$ probe names. Affine elimination retains $s <= p+1$ tuples preserving the mean vector. Rounding their weights to multiples of $1\/(m s)$ changes the weights by at most $1\/m$ in total absolute value. Thus the $m s$ copies have mean missing sum at most $4J L+1$ for every legal $U$, since each such sum is linear in the counts and lies in $[0,m]$. We round probabilities of entire tuples, not positions.

Pair every copy with all $m$ common thresholds $j\/m$, $1 <= j <= m$. At each position take the bits $[a >= j\/m]$, $[b >= j\/m]$. The fraction giving $01$ is $(floor(m b)-floor(m a))_+\/m <= (b-a)_++1\/m$. Every mark of $Z$ gives $10$, and every $10$ touches $Z$. Lemma 16 therefore applies with
$ N=m^2 s, quad P_1=8J L, quad K_1=(4J L+1)\/delta+1. $
The last unit accounts for the grid, separately from rounding the tuple weights. Since $log(2m)=O_c(b_d)$ the cost is $O_(c,delta)(J b_d^2+log(2+p))$. Discard labels marked at any unreported position or untouched at any reported position. The truth survives.

_Charging a matching._ Consider any surviving collection of equally many labels of each colour containing a core $A$, with pairwise disjoint petals and all labels contained in Alice's $x$. Do not assume the second packing budget. Match the colours bijectively, treating copies separately. Each match has intersection $A$. Every far match has at least $L\/2$ witnessing positions, all reported since a marked endpoint survived. At a fixed position choose one flagged endpoint for each match it witnesses. The differences from their partners are disjoint petals of measure at least $delta$ each. Thus at most $1\/delta$ matches charge the position; a repeated empty petal cannot supply a charge. There are at most
$ (8J L)\/(delta (L\/2))=16J\/delta $
far matches. If there were $q$ other matches, their $2q$ petals would each have size at most $(g+|A|)\/(2q)$. The total would also be at most $k-|A|$ by disjointness inside $x without A$, giving a forbidden layer packing of order $q$.

Consequently no such collection of order $Q=q+ceil(16J\/delta)$ exists, even in any later sublist. Run the phases of Theorem 8 from the empty set without its initial filter, as in Theorem 14, using $Q$ for the request bound. Alternating successes through request $2Q$, or $Q$ successes opposite an available $A$ together with $Q$ copies of $A$, would give just such a collection. The failed request, Bob's reply and the frequency reduction are unchanged. This costs $O(Q b_d^2)$ more bits, proving the theorem. $square$

For example, take $n=4$, $k=2$ and opposite labels ${1,2}$ and ${1,3}$. Here $q=1$ and the pair is far. One probe of unit mass uniform on ${1,2,3}$ can mark both at $delta=1\/3$, with $J=1$. Either truth gives $10$ at every position, so both labels survive. The capacity argument bounds a matching, not the number of surviving far pairs.

== An additive cost for the number of types

Return to physical incidence types as in Section 9: $p$ counts the distinct nonempty membership patterns of points across the labels. Write $e_p=log(2+p)$.

*Theorem 17 (window with additive support cost).* Suppose $s>0$, $rho >= 1$ and every positive $g+|S|$ lies in $[s,rho s]$. The colour costs
$ O(rho q b_d^2+e_p) $
deterministic bits, hence $O(rho H b_d^2+e_p)$ on full layers. For bounded $rho$ this gives $O(H b_d^2)$ even for $p <= 2^(O(H b_d^2))$.

_Proof._ As in Theorem 15, an empty-only list is trivial and for $rho>d$ use direct containment. Otherwise use the uniform probes on types $C$ with masses $(2q+1)|C|\/s$ from Section 12.2. Mark exactly the labels containing $C$ and take $delta=1$. All marked intersections have measure one. Touches equal marks and a flag means membership in the first label and nonmembership in the second, so the vectors number exactly $p$. The same total mass and load estimates give $c=3$, $J=(2q+1)rho$, including $u=0$. For a far pair with intersection $A$ and larger petal size $D$, the corresponding _label_ gives $s <= g+|A|+D < (2q+1)D$. The classes in this petal thus supply more than unit witnessing mass. Apply Theorem 16 and, only on the full layers, Theorem 11. $square$

= Finding a size window on arbitrary layers

Continue with $1 <= k <= n\/2$, $b_d=log(2d)$ and the physical types and $e_p$ of Section 13.3. No cover or frequency assumption is made. We first ignore the colours.

== One row for all private means

Suppose there are $h >= 1$ public states, each with a fixed probability law on a finite set of choices. A _table_ specifies one function on the support of each law. Fix a public family of at most $W >= 1$ possible whole tables for each player. Each player's private input specifies one table before communication. All arrays below are fixed public advice, independent of the private inputs. The cost counts bits, not local computation or the size of the advice.

*Lemma 17 (simultaneous means).* Let the functions take values in $[0,m]$, $m >= 1$, and let $0 < epsilon <= 1$. In $O(log(2+log(2W)))$ deterministic bits both players can learn a common row containing
$ s=ceil(256 h m^2\/epsilon^2) $
supported choices per state, repetitions allowed. In each state the averages on that row differ from the respective private means by at most $epsilon$ for both players. Conversely, for one uniform law on $N$ points and all Boolean functions, learning a common nonempty list of length at most $s$ at error $1\/4$ costs at least $log(3N\/(4s))$ bits.

_Proof._ Draw $J=2ceil(log(4W))+1$ independent rows, using $s$ independent draws from each law in each row. For a fixed table and state the sample mean is unbiased with variance at most $m^2\/s$. By Markov's inequality for its squared deviation and a union bound over the states, the probability that a row has error greater than $epsilon$ somewhere is at most $h m^2\/(s epsilon^2) <= 1\/256$. The probability that at least $J\/4$ rows are bad is at most $2^J 256^(-J\/4)=2^(-J)$, by considering subsets of $ceil(J\/4)$ rows. Since $2W 2^(-J)<1$, some array has fewer than $J\/4$ bad rows for every table.

Alice marks her good rows by ones and Bob marks his _bad_ rows by ones. Each can compute these marks locally. Strict majority accepts Alice and rejects Bob, so the threshold descent in Lemma 16 finds a $10$ position in $O(log(2J))$ bits. Its row is good for both players in all states.

Conversely fix Bob's input. At cost $c$ at most $2^c$ leaves are reached, and at each Bob knows one fixed list. Their union $V$ has size at most $2^c s$. If $|V|<3N\/4$, Alice can take the indicator of $V$. Its mean is below $3\/4$ but its average on the output list is one. This proves the bound. $square$

*Lemma 18 (selection after the state is known).* For each choice in state $j$ the players have private binary words of length $m_j <= m$. Suppose the tables of Hamming weights satisfy the family bound of Lemma 17; the words need not be determined by the weights. Pay $O(log(2+log(2W)))$ bits once. In any subsequently visited public state suppose $n_(10) <= P_1$ on every supported choice and the law mean of $n_(01)$ is at most $K_1$, for public nonnegative bounds. In $O(log(2h m))$ further bits both players can learn a supported choice whose words have distance at most
$ 2P_1+ceil(K_1)+2. $
Learning all its $10$ positions costs $O((1+P_1+K_1)log(2m))$ extra.

_Proof._ Use Lemma 17 with $epsilon=1$ on the weights. Cap the bounds at $m_j$. For the $s$ columns of the selected row in state $j$, let $a_i,b_i$ denote the private weights. Opposite errors of one give
$ 1/s sum_i (b_i-a_i) <= op("E") (n_(01)-n_(10))+2 <= K_1+2. $
This is a signed estimate: even exact preservation of both weights would not distinguish equal words from complementary words of equal weight.

Use the aligned blocks of Lemma 16 with $c_0=ceil(K_1)+3$. Alice's lead is at least $s(c_0-K_1-2) >= s$. Bob sends $sum_i b_i$ and the threshold one higher gives a public column with $b_i-a_i<c_0$. Its distance is $2n_(10)+b_i-a_i <= 2P_1+ceil(K_1)+2$ by integrality. The column names the original choice. Since the block string has length at most $s(2m+3)$, Bob's total and the descent cost $O(log(2h m))$. Apply the colouring and reply of Lemma 16 with radius $min(m_j,floor(2P_1+ceil(K_1)+2))$ for the extra report; an empty word needs no report. $square$

The transcript may select the state, not replace the private functions. For instance, take one law uniform on $4s$ choices and words of length four. Against Alice's zero words, Bob could switch after seeing the row to all ones on its distinct entries and zeros elsewhere. Then $P_1=0$ and $K_1=1$ suffice, but every column has distance four. Counting all these alternative tables in $W$ does not justify switching. Variants needed later can instead be included as separate states in each fixed table.

== A starting threshold with bounded missing weight

*Theorem 18 (size bracket).* In $O(b_d^3+e_p)$ deterministic bits both players can identify $u=0$ or learn the same positive $lambda$ with
$ lambda <= u=g+|Z| <= 4lambda. $
This holds also on private restrictions. The output need not give the exact size or the intersection.

_Proof._ Write $M=|Z|$. List in increasing order the distinct positive label sizes at least $g$, including also $g$ itself if positive, without duplicates. There are at most $d+1$ thresholds. An empty list forces $g=M=0$; otherwise the last threshold is at least $M$. At each threshold $L$ put
$ v_L(i)=max_(S in cal(F) : i in S, med |S| >= L) 1\/|S|, quad v_L(E)=sum_(i in E) v_L(i), $
$ B_L=v_L(Z), quad N_L=v_L(U), $
with empty maximum zero. The weights are constant on each type, vanish on points of no label and are nonincreasing in $L$. Bounding the maximum by the sum gives $v_L([n]) <= d$. Each point has weight at most $1\/L$; when $M >= L$ the label $Z$ contributes at least $1\/M$ at each of its points. Hence
$ B_L <= M\/L, quad N_L <= u\/L, quad M >= L ==> B_L >= 1. $ <bracket-weights>

Start with the whole list and $G=2^(ceil(log d))$. At the start of each stage we have a nonempty suffix, all earlier thresholds strictly below $M$, and $B_L <= G$, $N_L <= 8G$ throughout the suffix. This holds initially since both weights are at most $d$. For the signed test of Section 11.1 use the scaled difference
$ D_L=(N_L-B_L)\/G=(v_L([n])-v_L(x)-v_L(y))\/G in [-1,8]. $
Alice sends $ceil(v_L(x)\/G)$ modulo $16$ in four bits. Bob subtracts this residue and $v_L(y)\/G$ from $v_L([n])\/G$ modulo $16$. Replacing Alice's exact term by its ceiling gives a value $D'_L in (D_L-1,D_L]$, so Bob can recover it as the unique representative in $(-2,8]$. He signals a shortcut in one bit precisely when $D'_L>2$. A shortcut implies $M>L$: otherwise $g <= L$ and $M <= L$ give $N_L <= 2$. Without a shortcut $D_L<3$, so $N_L<B_L+3G <= 4G$.

Place an artificial shortcut just before the suffix and use the last real threshold as a known nonshortcut. Bisect until adjacent, replacing the endpoint whose answer agrees with the middle reply. All thresholds before the final upper endpoint $T$ are strictly below $M$, by the old invariant or the final real shortcut. Discard them. By monotonicity of the _weights_, not of the replies, $B_L <= G$ and $N_L <= 4G$ throughout the retained suffix. This reset costs at most $5ceil(log(d+1))$ bits.

== Fixed choices for every suffix

Before any communication make a state for every pair $(T,G)$ of a real threshold and a power of two from one to $2^(ceil(log d))$, whether visited or not. Thus $h <= (d+1)(1+ceil(log d))$. We construct the law for each state using only public data. At a state reached after a reset, one tuple will give estimates
$ |hat(B)_L-B_L| <= eta G quad "for every remaining" L >= T. $ <suffix-estimate>
Use $(A_0,eta)=(1024ceil(b_d),1\/8)$ for Theorem 18. We also prove the estimates for $(4096ceil(b_d),1\/16)$ for use in Theorem 20.

For each type $C$ and each suffix threshold $D$ give the symbol $(C,D)$ mass
$ |C|(v_D(i)-v_(D^+)(i)), quad i in C, $
where $D^+$ denotes the successor, with zero weights at the upper sentinel. Omit zero masses. A symbol is active at $L$ if $L <= D$. Telescoping over $D >= L$ gives active mass $|C| v_L(i)$ for the type. The total mass is $W=v_T([n]) <= d$. Put $W_*=max(W,G)$ and add a never-active dummy of mass $W_*-W$ if positive. There are at most $p(d+1)+1$ symbols. Even if $W=0$, the new total is positive.

Within this state put $m=ceil(A_0 W_*\/G)$ and $a_0=m G\/W_*$. Then $A_0 <= a_0 <= A_0+1$ and $m <= A_0 d+1$. Sample $m$ independent symbols in proportion to their masses. For each public label $S$ with $v_T(S) <= G$ and each suffix threshold $L$, count the positions active at $L$ whose type is contained in $S$, writing $D_(S,L)$ for this count. Each type lies wholly inside or outside $S$, so the mean is $mu=m v_L(S)\/W_* <= a_0$. Require each such count to differ from its mean by at most $eta a_0$.

For a sum $D'$ of independent indicators of mean $mu <= a_0$, multiplying moments and using $1+z <= exp(z)$ gives, for $0<t<3$,
$ op("E") exp(plus.minus t(D'-mu)) <= exp(mu(exp(plus.minus t)-1 minus.plus t)) <= exp((a_0 t^2) / (2(1-t\/3))). $
The last step bounds absolute values in the series using $j! >= 2 dot 3^(j-2)$ for $j >= 2$. Markov's inequality with $t=eta\/(1+eta\/3)$ gives failure probability at most $2 exp(-eta^2 a_0\/(2(1+eta\/3)))$ for a single count. The exponents are $-3a_0\/400$ and $-3a_0\/1568$, respectively. Since $min(3 dot 1024\/400,3 dot 4096\/1568)>7 ln 2$, the union bound over the tests is at most $2d(d+1)(2d)^(-7)<1\/2$. Condition on their simultaneous success. At a reset state the truth $Z$ is eligible and all real positions are active at $T$, so on _every_ retained tuple
$ D_(Z,T) <= (1+eta)a_0, quad |(G\/a_0)D_(Z,L)-B_L| <= eta G quad (L >= T). $
Thus $hat(B)_L=(G\/a_0)D_(Z,L)$ satisfies @suffix-estimate.

For any fixed legal $U$ score each real symbol by $|C inter U|\/|C|$ and the dummy by zero. The unconditioned mean score sum is $m N_T\/W_*$ by telescoping. By nonnegativity, at a reset state the conditional mean is at most
$ 2m N_T\/W_* = 2a_0 N_T\/G <= 8a_0. $
As in Section 13.2, compress the conditional count vectors, this time retaining the threshold as part of each symbol. Rounding gives $m s$ tuple copies with $s <= p(d+1)+2$ and mean score sum at most $8a_0+1$. The same public law works for every such $U$; only the score sum uses a mean, not the simultaneous count guarantees.

Pair the copies with the $m$ common thresholds $j\/m$ of @type-sign, using $00$ on the dummy. At a real position the private quantities are $|C inter x|\/|C|$ and $|C without y|\/|C|$. Exactly the positions with $C subset.eq Z$ give $10$, _before_ any filtering by activity. Indeed they give $(1,0)$, and otherwise the second quantity exceeds the first by $|C inter U|\/|C|$ or equals it. As in Section 13.2 the grid adds at most one to the mean $01$ count. Thus at each reset state the hypotheses of Lemma 18 hold with
$ N=m^2 s " choices", quad P_1=(1+eta)a_0, quad K_1=8a_0+2. $

Write $m_*$ for the largest word length. We have $m_*=O(d b_d)$ and at most $N_*=m_*^2(p(d+1)+2)$ choices per state. Each private weight is an integer between zero and $m_*$, so each side has at most
$ W_0=(m_*+1)^(h N_*) $
possible whole weight tables. The words are fixed by the private input and the public choices for all states, not just the ones the transcript visits. Lemma 18 therefore costs $O(log(2+log(2W_0)))=O(b_d+e_p)$ bits _once_, before the resets. At each reset state the players select a choice at cost $O(log(2h m_*))=O(b_d)$ and distance at most $2(1+eta)a_0+ceil(8a_0+2)+2=O(b_d)$. For Theorem 18 they spend $O(b_d^2)$ more to learn all its $10$ positions. Counting the reported positions active at each $L$ gives $D_(Z,L)$ and hence @suffix-estimate.

== Reducing the error scale

At each stage reset as in Section 14.2, then estimate the whole suffix by Section 14.3 with $eta=1\/8$.

+ If $G >= 4$, discard through the last $L$ with $hat(B)_L>3G\/8$, discarding nothing if absent. Such an $L$ has $B_L>G\/4 >= 1$, so $M>L$ by @bracket-weights. This cannot discard the last real threshold. All remaining $B_L$ are at most $3G\/8+G\/8=G\/2$, and $N_L <= 4G=8(G\/2)$ by the reset. Halve $G$ and repeat.
+ For $G=1$ or $2$ the errors are at most $1\/4$. Choose the largest remaining $L$ with $hat(B)_L >= 3\/4$, if any. Then $B_L >= 1\/2$, so $M >= L\/2$. If $M >= T$ then $M$ itself is a remaining threshold and $B_M >= 1$, so it qualifies even at equality. Thus $M <= L$, also true if $M<T$. Since $g <= L$ we have $L\/2 <= u <= 2L$. Return $lambda=L\/2$.
+ If no threshold qualifies at this last scale, no positive $M >= g$ is possible: it would be listed and all skipped thresholds are _strictly_ below $M$. If $g>0$ then $g <= u < 2g$; return $lambda=g$. Otherwise $M=0$ and both return zero.

There are at most $1+ceil(log d)$ iterations. The signed resets together cost $O(b_d^2)$ bits. Adding the single row cost and the selections and reports gives $O(b_d^3+e_p)$, proving Theorem 18. $square$

== Colour at all sizes

*Theorem 19 (all sizes).* For arbitrary assigned colours the deterministic cost is
$ O((q+b_d)b_d^2+e_p). $
On the full layers let $R$ be public-coin cost at pointwise error at most $1\/3$ on the promise, and let a real matrix of rank $r$ on the full product take values in $[0,1]$ everywhere and approximate the colour within $1\/3$ on the promise. With $H=min(1+R,log^2(2+r))$ the cost is
$ O((H+b_d)b_d^2+e_p), $
in particular $O(H b_d^2)$ when $H >= b_d$ and $e_p=O(H b_d^2)$.

_Proof._ Run Theorem 18. If $u=0$ then $Z=emptyset$ and its colour is public. Otherwise retain exactly the labels with $lambda <= g+|S| <= 4lambda$. The resulting list contains $Z$. Restricting incidence patterns to the retained labels can merge them or make them empty but cannot increase their number. A layer packing on the sublist is a packing on the original list with the same core and budgets. Thus Theorem 17 _before comparison_, at ratio four, costs at most $O(q b_d^2+e_p)$ additional bits, even on the inputs restricted by the transcript. Add the bracket cost and apply Theorem 11 only to the original full layers. $square$

The conclusion uses a public list of attainable intersections, not just a low-rank approximation to a general communication matrix. Even for polynomially many types the bracket contributes $O(b_d^3)$, which need not be $O(H b_d^2)$ for small $H$.

== A conditional reduction to one prefix cut per stage

*Theorem 20 (strict prefix cut).* Suppose the following task costs at most $F(d)$ deterministic bits. For any $1 <= m <= (2d)^15$ and public $a in [4096ceil(b_d),4096ceil(b_d)+1]$, the players hold binary words of length $m$ at distance at most $100000 b_d$. Their set of $10$ positions belongs to a public list of at most $d$ subsets of $[m]$, possibly including the empty set. Write $c(i)$ for the number of $10$ positions among the first $i$. Both players must learn an integer $0 <= j <= m$ such that
$ c(j)<7a\/16, quad j=m " or " c(j+1)>5a\/16. $
Then the bracket of Theorem 18 costs $O(b_d^2+e_p+b_d F(d))$ bits, also on private restrictions. Colour costs $O(q b_d^2+e_p+b_d F(d))$, hence $O(H b_d^2+e_p+b_d F(d))$ on the full layers.

_Proof._ Such an index exists: take the last prefix with $c(i) <= 6a\/16$. The hypothesis concerns its communication cost. Return the answer directly for a singleton list. Otherwise use the same resets, row and selections, starting at $G=2^(ceil(log d))$ and stopping at $G=2$. Use the second pair of parameters in Section 14.3 and put $a=a_0$. Since $ceil(b_d) <= 2b_d$ and $b_d <= d$ for integral $d >= 1$, we have $m <= 8192d^2+1 <= (2d)^15$. The selected distance is at most
$ 2(17a\/16)+ceil(8a+2)+2 <= (81\/8)a+5 < 100000 b_d, $
using $a <= 8192 b_d+1$.

Instead of recovering the positives, sort the real positions by _decreasing_ last active threshold $D$, breaking ties in original order, and put dummies last. This public permutation preserves distance. For every eligible label $S$ list the real positions whose type lies in $S$, in the new order. These projections include the actual $10$ set by the grid construction. Coalesce duplicates but keep the original parameter $d$. Apply the hypothesized protocol once.

Let $r_L$ be the public length of the active prefix at threshold $L$, so $D_(Z,L)=c(r_L)$. Call $L$ high if $r_L>j$ and low otherwise. High thresholds form an initial segment since $r_L$ is nonincreasing. At a high threshold $j<m$ and $c(r_L) >= c(j+1)>5a\/16$; at a low threshold $c(r_L) <= c(j)<7a\/16$. By @suffix-estimate with $eta=1\/16$,
$ L " high " ==> B_L>G\/4, quad L " low " ==> B_L<G\/2. $
The players need neither count. This also covers cuts at zero or $m$ and empty active prefixes.

For $G >= 4$ discard the high thresholds. They are strictly below $M$ by @bracket-weights, and the lows obey the next invariant after halving, since $N_L <= 4G$. At $G=2$ every remaining $L <= M$ must be high: $B_L >= 1$ rules out a low. If a largest high $L$ exists then $B_L>1\/2$ gives $M>L\/2$, while $M <= L$ since either $M<T$ or $M$ itself is a remaining high threshold. Return $L\/2$ as before. If there is no high threshold use the absence rule of Section 14.4. Both strict inequalities matter: at $G=4$ a weak high bound could discard $L=M$ with $B_M=1$, and at $G=2$ a weak low bound could miss it.

The one row costs $O(b_d+e_p)$, and each of $O(b_d)$ stages costs $O(b_d+F(d))$. Add the single window protocol of Theorem 19 for colour. $square$

= Open questions

+ The constants. The proof gives $30 b^2 + 6$. On the small random instances tried in `Check.py` (ground sets of at most $10$ elements) the protocol never used more than $4 b^2$ bits; this is a remark about small instances only. Is $b^2 + O(b)$ achievable?
+ Promises. Which restrictions on the product (for instance, unions of few product sets) still allow $"polylog"(d)$ bits? For the decision problem of Section 5 on full cubes the answer is: those with $B = "polylog"(d)$. Can the factor $log^2 d$ in Corollary 6 be lowered?
+ Layers. Can the quadratic dependence on $h$ in Theorem 7 or on $q$ in Theorem 10 be improved? What characterizes lists allowing polylogarithmic recovery beyond the load criterion?
+ Colour on unrestricted layers. Can the additive $e_p$ in Theorems 17 and 19 be removed? Can the strict prefix cut of Theorem 20 be found with $F(d)=O(b_d)$ bits? This would give $O(q b_d^2)$ bits whenever $e_p=O(q b_d^2)$, even for $q<b_d$.
+ Randomized protocols. Is the randomized complexity $O(b)$, or $O(b log b)$?
+ Many parties. Is the dependence $p^2 b^2$ of the remark in Section 4 necessary, and what happens in the number-on-forehead model?
+ Efficiency. Can the players compute their messages in time polynomial in $b$ and the description of their own input, given suitable access to the families?

= Lean formalization

`JointRow.lean` proves the finite selection steps of Lemmas 17–18 from second-moment guarantees, signed load transfer, residue decoding and the reset, the strict-cut implications and terminal bracket, and the combined cost inequality. It does not construct the concentration estimates, a cheap strict-cut protocol or the full-layer rank comparison.

For Sections 13–14, `AllSizes.lean` proves ordered descent through a supplied monotone formula, the aligned unary advantage and recovery bound, the charging inequality for a disjoint matching, and the physical flag calculation. It proves bisection without monotonicity, halving with a strict cutoff, the inclusive terminal bracket, retention of the truth and the type bound, and the final cost reductions. The shallow formula construction, simultaneous concentration and assembly of the protocols remain on paper.

For Sections 11–12, `Window.lean` proves the residual-cover charges, adjacent bracket and shortcut implications, the restart bound and fine-pass inequality, conditional load, threshold roles, elimination of separated pairs, private packing budgets and the incidence and separation estimates for the window. It takes the numerical accuracy and simultaneous list guarantees as hypotheses. Their construction and the end-to-end bit bounds are proved on paper.

The Lean 4 / Mathlib files (namespace `IntersectionProtocol`) formalize the intersection bound with the constant $30 b^2 + 6$, its rectangle-partition corollary, both deterministic promise bounds and the deterministic layer constructions through Theorem 11. Sets are `Finset α` for an arbitrary type `α` with decidable equality, families are `Finset (Finset α)`, `patterns X Y` is $P(X, Y)$, and `Solvable c X Y` is the inductive predicate of Section 2 (a leaf rule for at most one possible answer and two rules in which Alice or Bob covers his family by two families). `Protocol α` is the type of intersection protocol trees, with `eval` and `depth`. The promise results use binary trees with arbitrary leaf labels; the depth bound holds also on unpromised inputs. In the few-subsets part, `NA`, `NB`, `silentA`, `silentB` and `next` are $NA_Z$, $NB_Z$, $sil_A$, $sil_B$ and $Z |-> Z'$, with $P$ and $d$ passed as parameters, and `V P j S` is $V_j (S)$. `Axioms.lean` reports the theorem dependencies.

#table(
  columns: (2.1fr, 2.6fr, 1.2fr),
  inset: 5pt,
  [*Statement*], [*Lean theorem*], [*File*],
  [Lemma 1(a): solvability equals protocol depth], [`solvable_iff_protocol`], [`Basic.lean`],
  [Lemma 1(b), (c)], [`Solvable.mono`, `Solvable.mono_cost`, `Solvable.swap`, `Solvable.card_le_pow`], [`Basic.lean`],
  [Lemma 2 (multi-way messages)], [`Solvable.multiway`, `Solvable.multiway_bob`], [`Basic.lean`],
  [Lemma 3(b) (trivial protocol)], [`solvable_two_mul`], [`Basic.lean`],
  [Lemma 4 (many subsets)], [`many_subsets`], [`Phase.lean`],
  [Lemma 5 (cost of the stages)], [`stages`], [`Phase.lean`],
  [Lemma 6 (crossed witnesses)], [`inter_large`, `crossed`], [`Phase.lean`],
  [Lemma 7 (counting)], [`V_step`, `V_lower`, `V_upper`, `count_contra`, `iterate_empty`], [`Phase.lean`],
  [Lemma 8 (a phase)], [`phase`], [`Phase.lean`],
  [Theorem 1], [`phase_count`, `main`, `main_protocol`, `lower`], [`Main.lean`],
  [Corollary 2], [`partition_protocol`], [`Tree.lean`],
  [Lemma 9 (potential)], [`loss_mul`, `frac_loss`, `potential_step`], [`Promise.lean`],
  [Lemma 10 (the last step)], [`forbidden_sum`, `greedy`, `IsWitness`, `light_witness`, `light_loss`], [`Promise.lean`],
  [Theorem 5(a): number of phases and bits], [`potential_init`, `phases_le`, `phases_le_packing`, `promise_bits`], [`Promise.lean`],
  [Lemma 11 (maximum packing and embedding)], [`packing_attained`, `IsWitness.embed`], [`Packing.lean`],
  [Theorem 5(a), (b): trees and lower bound], [`promise_protocol`, `promise_lower`], [`Deterministic.lean`],
  [Lemma 12 (rectangles without singleton intersections)], [`rect_disjoint_le`], [`Promise.lean`],
  [Lemma 13 (uniqueness given a proper colouring)], [`Layer.decode_unique`], [`Layer.lean`],
  [Lemma 14 (prefix test given accurate estimates)], [`Layer.score_eq`, `Layer.missing_card`, `Layer.lower_bounds`, `Layer.prefix_test`], [`Layer.lean`],
  [Theorem 7 (loads and one shielding step)], [`Layer.load_sum`, `Layer.uniform_bound`, `Layer.light_many`, `Layer.shield_step`], [`Layer.lean`],
  [Theorem 7 (recovery)], [`Layer.Loads.recover`, `Layer.recovery_gap`], [`Recovery.lean`],
  [Theorem 8 (public core)], [`Core.protocol`], [`CoreTree.lean`],
  [Theorem 9 (indexed dictionary)], [`Blocks.indexed_protocol`], [`Indexed.lean`],
  [Theorem 10 (large labels)], [`Layer.large_protocol`], [`Large.lean`],
  [Theorem 11 (deterministic)], [`Types.protocol`], [`Incidence.lean`],
)

*How the statements match.* `main` states `Solvable (30 * (Nat.clog 2 (patterns X Y).card) ^ 2 + 6) X Y`; `Nat.clog 2 d` is $ceil(log_2 d)$ (and $0$ for $d <= 1$). `main_protocol` states the existence of a tree `t` with `t.depth ≤ 30 * b ^ 2 + 6` and `t.eval x y = x ∩ y` for all `x ∈ X`, `y ∈ Y`, and `lower` states `(patterns X Y).card ≤ 2 ^ t.depth` for every such tree. `phase_count` is the induction in the proof of Theorem 1, and `phase` is Lemma 8 with hypothesis `H : ∀ X' Y', 8 * (patterns X' Y').card ≤ 7 * d → Solvable c X' Y'`. `many_subsets` assumes $d >= 3$ and proves the bound $7d\/8$ (through the count $d - |P_(<= U)| + 1$); the sharper $3d\/4$ for $d >= 4$ is not stated in Lean. `stages` is Lemma 5 for an arbitrary starting box, with the iterate `(next P d)^[m] Z`. `V_lower` and `iterate_empty` are Lemma 7(a) and (c) for the boxes obtained from `(X, Y)`; `count_contra` is the final inequality. The family `{x ∈ X' : S ⊆ x}` is written `X'.filter (S ⊆ ·)`. Lemma 3(a) is used inside the proof of `solvable_two_mul` and is not stated separately.

In `Promise.lean`, a witness (`IsWitness P col T q l`) is a list `l` of members of `P` containing `T`, with colours `q` times `false` followed by `q` times `true` (the order is immaterial in the text), whose petals `A \ T` are pairwise disjoint at distinct positions (`List.Pairwise`), so that a pattern equal to `T` may repeat. `greedy` is the greedy choice in the proof of Lemma 10 for arbitrary labels, petals and nonnegative rational weights: if every label is light and each colour has weight greater than $(2q - 1) a$, every sequence of at most $2q$ colours is realised by labels with pairwise disjoint petals. `light_loss` is Lemma 10: if the weights give each colour weight $1\/2$ on the pool and there is no witness with `B + 1` labels of each colour, the light members of `pool.filter (T ⊆ ·)` have weight at most $1 - 1\/(4(B + 1))$. `potential_step` is Lemma 9 for counts, `phases_le` states that a quantity multiplied by at most $1 - a$ per phase, starting at most at $Phi_0$ and still at least $1$ after $k$ phases, has $k a <= ln Phi_0$, and `promise_bits` gives $(k + 1)(2L + 3) <= (8 (B + 1) ln(d\/2) + 1)(2L + 3)$. `rect_disjoint_le` is Lemma 12 for families of subsets of an arbitrary finite set.

`promise_protocol` uses the actual maximum packing, not an assumed estimate of it. `promise_lower` embeds the shared-index problem and counts disjoint input pairs through the tree, giving $B log_2(3/2)$ bits. The information-theoretic and approximate-rank parts of Theorem 5 and the resulting comparisons in Corollary 6 remain paper proofs.

For Lemma 13 the Lean proof uses buckets instead of a sign matrix. With $p <= 2^L$ coordinates and integer budget $K >= 1$, choose words over $512 K$ symbols of length $512 K(L+1)$, with at most $4(L+1)$ agreements between distinct words. In each row send each bucket sum rounded down in units of $1/16$, modulo $64$. Two compatible vectors differ by at most $2K$ in one-norm. For any fixed coordinate, some row has interference at most $1/32$ from the others. The residues in that bucket force equal rounded sums, giving error below $1/8$. `Buckets.code` and `Buckets.sketch` include existence and decoding.

`Layer.Loads.recover` constructs the prefixes, runs their tests and retains the truth through each shielding step, including the representative variant. `Layer.recoveryBits_le` bounds depth by $600000000 H^2 (L+1)^2$ with $L=ceil(log_2 d)$. `Core.protocol` completes the colour computation from a public core. `Core.embedding` and `Core.layer_lower` give the deterministic packing obstruction on full layers.

For Theorem 9 the indexed construction permits repeated blocks. It removes duplicates, searches for the scale and verifies the final union before completing the colour computation. For Theorem 10, two subset tests verify the returned large name before the fallback to the empty core. For Theorem 11, `Types.protocol` constructs the incidence classes, runs the coarse search and signed fine selection and completes the core. No bracket is assumed as an input to these protocols.

For Theorem 12, `Threshold.lean` proves whole-block verification given the tuple hypotheses. `Schedule.lean` proves sparse rounding with support reduction, the fractional charge bound, and the existence of a uniform list with the required hit cap and mean bound from the block sizes, incidence restrictions, type partitions and crossing inequalities. The two modules prove these steps separately. The complete scheduling and communication bounds from Theorem 12 onward and the randomized and rank comparisons remain paper proofs.

`main_complexity` and `promise_complexity` in `Complexity.lean` pass from trees to the optimal deterministic depths. For a nonconstant coloured list the latter gives, in particular, $D <= 85 B ceil(log_2 d)^2$. The cited separation and rank–cover results of Propositions 3 and 4, the promise example of Section 4 and the many-party remark are not formalized.

_Finite checks._ The script `Check.py` uses only the Python standard library and runs in a few seconds. It runs the protocol of Section 3, recursively on every rectangle it reaches, on about $400$ random rectangles (ground sets of $5$ to $10$ elements, families of up to $16$ sets) and a few structured ones, and asserts the trace count, the bounds of Lemma 4, the bound $7d\/8$ after every announcement, Lemma 6, the emptiness of $Z_(2b)$, the phase cost $5b$ and the total bound $30 b^2 + 6$; it checks the trivial protocol, the arithmetic of Lemma 7(c) and of the proof of Theorem 1, the partition encoding and the count $n + 1$ of the promise example. For Section 5 it computes $B$ by brute force and runs the protocol of Section 5.1 with exact integer weights on all $6560$ nonempty coloured lists of subsets of a $3$-element ground set, on $190$ random lists over $4$ and $5$ elements and on the example with repeated empty petals for $n <= 6$: on every promised pair the output is correct, in every branch of every phase the weight lost is at least $alpha$ and the potential drops by the factor $1 - alpha$, and the numbers of phases and bits stay within Theorem 5(a); for $n >= 5$ it confirms that Lemma 10 fails for that example if $B$ is replaced by $1$. It also checks Lemma 12 on all rectangles for $s <= 2$ and on random ones for $s = 3, 4$, the density formula and the derivative identity of Section 5.5 on random matrices in exact arithmetic, and the numerical side conditions. It is not part of any proof.

For Section 7 the script checks every nonempty prefix on promised pairs of several small layers, including ties and positive gaps, and tests both possible answers when the true label is shielded. Separate cases force a false hit on a representative and the very negative shortcut. It uses orthogonal sign columns and modular transmission of floor measurements for small instances; this does not check the asymptotic bit bound of Lemma 13.

For Sections 8–10 the script also checks the layer packing budget, the core-completion protocol on small layers, the signs of both threshold crossings and the need for a whole-block check after a type hit.

= References

\[1\] A. V. Aho, J. D. Ullman and M. Yannakakis. _On notions of information transfer in VLSI circuits._ Proceedings of the 15th ACM Symposium on Theory of Computing (STOC), 1983, 133–139. \
\[2\] M. Göös, T. Pitassi and T. Watson. _Deterministic communication vs. partition number._ Proceedings of the 56th IEEE Symposium on Foundations of Computer Science (FOCS), 2015; SIAM Journal on Computing, 2018. \
\[3\] A. Ambainis, M. Kokainis and R. Kothari. _Nearly optimal separations between communication (or query) complexity and partitions._ 31st Conference on Computational Complexity (CCC 2016), LIPIcs 50, 4:1–4:14, doi:10.4230/LIPIcs.CCC.2016.4. \
\[4\] L. Lovász and M. Saks. _Communication complexity and combinatorial lattice theory._ Journal of Computer and System Sciences 47(2):322–349, 1993; conference version _Lattices, Möbius functions and communication complexity_, 29th IEEE Symposium on Foundations of Computer Science (FOCS), 1988, 81–90. \
\[5\] R. Ahlswede, N. Cai and U. Tamm. _Communication complexity in lattices._ Applied Mathematics Letters 6(6):53–58, 1993. \
\[6\] J. Brody, A. Chakrabarti, R. Kondapally, D. P. Woodruff and G. Yaroslavtsev. _Beyond set disjointness: the communication complexity of finding the intersection._ Proceedings of the ACM Symposium on Principles of Distributed Computing (PODC), 2014. \
\[7\] E. Kushilevitz and N. Nisan. _Communication Complexity._ Cambridge University Press, 1997. \
\[8\] A. A. Razborov. _On the distributional complexity of disjointness._ Theoretical Computer Science 106(2):385–390, 1992. \
\[9\] M. Yannakakis. _Expressing combinatorial optimization problems by linear programs._ Journal of Computer and System Sciences 43:441–466, 1991. \
\[10\] L. Lovász. _Communication complexity: a survey._ In _Paths, Flows, and VLSI-Layout_, Springer, 1990, 235–265. \
\[11\] A. Knop, S. Lovett, S. McGuire and W. Yuan. _Log-rank and lifting for AND-functions._ Proceedings of the 53rd ACM Symposium on Theory of Computing (STOC), 2021, 197–208. \
\[12\] Z. Bar-Yossef, T. S. Jayram, R. Kumar and D. Sivakumar. _An information statistics approach to data stream and communication complexity._ Journal of Computer and System Sciences 68(4):702–732, 2004; conference version in FOCS 2002. \
\[13\] V. Kaibel and S. Weltge. _A short proof that the extension complexity of the correlation polytope grows exponentially._ Discrete & Computational Geometry 53:397–401, 2015. \
\[14\] P. Borwein and T. Erdélyi. _Polynomials and Polynomial Inequalities._ Graduate Texts in Mathematics 161, Springer, 1995. \
\[15\] N. Nisan and M. Szegedy. _On the degree of Boolean functions as real polynomials._ Computational Complexity 4(4):301–313, 1994. \
\[16\] L. G. Valiant. _Short monotone formulae for the majority function._ Journal of Algorithms 5(3):363–366, 1984, doi:10.1016/0196-6774(84)90016-6. \
\[17\] M. Karchmer and A. Wigderson. _Monotone circuits for connectivity require super-logarithmic depth._ SIAM Journal on Discrete Mathematics 3(2):255–265, 1990, doi:10.1137/0403021.
