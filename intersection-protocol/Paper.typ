#set document(title: "Learning an intersection with O(log² d) bits, where d is the number of possible answers")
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

22 December 2026]

*Abstract.* Alice holds a set $x$ from a finite family $X$ and Bob a set $y$ from a finite family $Y$. Both must learn $x inter y$. Let $d$ count the distinct intersections on $X times Y$ and $b = ceil(log_2 d)$. We give a deterministic protocol using at most $30 b^2 + 6$ bits, independent of the ground set and the sizes of the families. Each phase costs at most $5 b$ bits and reduces the number of possible answers by a factor of at least $8\/7$. Known results give $O(b^3)$ bits. Encoding a partition into $chi$ monochromatic rectangles as an intersection problem recovers the classical $O(log^2 chi)$ bound of Aho, Ullman and Yannakakis with a worse constant; the separation of Ambainis, Kokainis and Kothari shows that the exponent $2$ cannot be lowered.

A promise on the pair of inputs changes the problem. Suppose the intersection belongs to a public list of $d$ patterns. On the full cubes, deciding a prescribed nonconstant colour costs between $B log(3\/2)$ and $O(B log^2 d)$ bits for a sunflower-type packing number $B$. We show $B = O(R + 1)$ for randomized complexity $R$, and $B = O(log^2 (2 + r))$ for $[0,1]$-valued rank-$r$ approximations with error $1\/3$ on the promise. On the $k$-layers of $[n]$, with $g = n - 2k >= 0$, we instead give an _exact recovery_ protocol using $O(h^2 log^2 (2d))$ bits if each coordinate occurs in at most $h >= 1$ patterns and each nonempty pattern has size at least $g$. At $n = 2k$ the size condition disappears. The full-product theorem and parts of both promise arguments are formalized in Lean 4 with Mathlib (Section 9).#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/intersection-protocol")]

= Results

Let $Omega$ be a set (of any size) and let $X, Y$ be finite families of finite subsets of $Omega$. Alice receives $x in X$ and Bob receives $y in Y$; every pair in $X times Y$ is a possible input. They communicate by a deterministic protocol, and at the end both must know $x inter y$. Put
$ P = P(X, Y) = {x inter y : x in X, y in Y}, quad d = |P|, quad b = ceil(log_2 d) $
(with $b = 0$ for $d <= 1$). The members of $P$ are the _possible answers_; they are sets, and $d$ counts distinct sets, not their sizes. Write $Dcc(X, Y)$ for the least depth of a protocol tree solving the task (Section 2). Logarithms are to base two.

*Theorem 1.* $b <= Dcc(X, Y) <= 30 b^2 + 6$.

The lower bound holds because the leaves of a protocol tree must carry at least $d$ distinct labels. The theorem concerns the full product $X times Y$; Section 4 shows that it fails badly under a promise on the joint inputs, and Section 5 determines, up to a factor $log^2 d$, the complexity of a decision version in which the intersection is promised to lie in a list of $d$ coloured patterns (Theorem 5).

Section 7 returns to recovering the intersection itself. If the inputs have equal size $k$ and the list has bounded coordinate frequency, Theorem 7 gives a sufficient condition for recovery with no dependence on the largest pattern size. In particular, empty and the singletons, the hard example on full cubes, admit $O(log^2 (2d))$ bits on the middle layer.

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

_The derivative at $z = 0$ is small._ For $z in [0, 2\/3]$, that is $kappa in [-1\/2, 1\/2]$, $F_V (z)$ is an average of entries of $M'$, so $|G_V| <= 1$ there. Let $G_m$ be the part of degree at most $m$ of $G_V$. On $[-1\/2, 1\/2]$, $|G_V - G_m| <= sqrt(r) 2^(-m - 1)$, and at $kappa = -1\/2$ the derivatives differ by at most $sum_(j > m) j |a_j| 2^(1 - j) <= (m + 1) 2^(-m) sqrt(r)$. With $L = ceil(log(2 + r)) >= 1$ we have $sqrt(r) <= 2^(L\/2)$ and $m = 2L + 5$, so $sqrt(r) 2^(-m - 1) <= 1$ and $(3\/2)(m + 1) 2^(-m) sqrt(r) <= (3\/2)(2L + 6) 2^(-3L\/2 - 5) <= 1$. Thus $|G_m| <= 2$ on $[-1\/2, 1\/2]$, and Markov's inequality for polynomials (a polynomial $f$ of degree at most $m$ satisfies $|f'| <= 2 m^2 ell^(-1) max |f|$ on an interval of length $ell$; see \[14\]) gives $|G'_m (-1\/2)| <= 4 m^2$. Since $dif kappa \/ dif z = 3\/2$,
$ |F'_V (0)| <= (3\/2)(4 m^2 + (m + 1) 2^(-m) sqrt(r)) <= 6 m^2 + 1. $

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

= Open questions

+ The constants. The proof gives $30 b^2 + 6$. On the small random instances tried in `Check.py` (ground sets of at most $10$ elements) the protocol never used more than $4 b^2$ bits; this is a remark about small instances only. Is $b^2 + O(b)$ achievable?
+ Promises. Which restrictions on the product (for instance, unions of few product sets) still allow $"polylog"(d)$ bits? For the decision problem of Section 5 on full cubes the answer is: those with $B = "polylog"(d)$. Can the factor $log^2 d$ in Corollary 6 be lowered?
+ Layers. Theorem 7 gives exact recovery for bounded frequency at the middle layer and when the nonempty sizes cover the gap $g$. Can the quadratic dependence on $h$ be improved? What characterizes lists allowing polylogarithmic recovery beyond the load criterion, and what is the corresponding criterion for deciding just a specified colour on layers?
+ Randomized protocols. Is the randomized complexity $O(b)$, or $O(b log b)$?
+ Many parties. Is the dependence $p^2 b^2$ of the remark in Section 4 necessary, and what happens in the number-on-forehead model?
+ Efficiency. Can the players compute their messages in time polynomial in $b$ and the description of their own input, given suitable access to the families?

= Lean formalization

The Lean 4 / Mathlib files (namespace `IntersectionProtocol`) formalize Lemmas 1 to 8 and Theorem 1 with the constant $30 b^2 + 6$, and, for Section 5, Lemma 9, Lemma 10, Lemma 12 and the arithmetic of the proof of Theorem 5(a) (file `Promise.lean`). Sets are `Finset α` for an arbitrary type `α` with decidable equality, families are `Finset (Finset α)`, `patterns X Y` is $P(X, Y)$, and `Solvable c X Y` is the inductive predicate of Section 2 (a leaf rule for at most one possible answer and two rules in which Alice or Bob covers his family by two families). `Protocol α` is the type of protocol trees, with `eval` and `depth`. In the few-subsets part, `NA`, `NB`, `silentA`, `silentB` and `next` are $NA_Z$, $NB_Z$, $sil_A$, $sil_B$ and $Z |-> Z'$, with $P$ and $d$ passed as parameters, and `V P j S` is $V_j (S)$. All listed theorems use only `propext`, `Classical.choice` and `Quot.sound` (the file `Axioms.lean` prints them); there is no `sorry`, no added axiom and no `native_decide`.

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
  [Lemma 9 (potential)], [`loss_mul`, `frac_loss`, `potential_step`], [`Promise.lean`],
  [Lemma 10 (the last step)], [`forbidden_sum`, `greedy`, `IsWitness`, `light_witness`, `light_loss`], [`Promise.lean`],
  [Theorem 5(a): number of phases and bits], [`potential_init`, `phases_le`, `phases_le_packing`, `promise_bits`], [`Promise.lean`],
  [Lemma 12 (rectangles without singleton intersections)], [`rect_disjoint_le`], [`Promise.lean`],
  [Lemma 13 (uniqueness given a proper colouring)], [`Layer.decode_unique`], [`Layer.lean`],
  [Lemma 14 (prefix test given accurate estimates)], [`Layer.score_eq`, `Layer.missing_card`, `Layer.lower_bounds`, `Layer.prefix_test`], [`Layer.lean`],
  [Theorem 7 (loads and one shielding step)], [`Layer.load_sum`, `Layer.uniform_bound`, `Layer.light_many`, `Layer.shield_step`], [`Layer.lean`],
)

*How the statements match.* `main` states `Solvable (30 * (Nat.clog 2 (patterns X Y).card) ^ 2 + 6) X Y`; `Nat.clog 2 d` is $ceil(log_2 d)$ (and $0$ for $d <= 1$). `main_protocol` states the existence of a tree `t` with `t.depth ≤ 30 * b ^ 2 + 6` and `t.eval x y = x ∩ y` for all `x ∈ X`, `y ∈ Y`, and `lower` states `(patterns X Y).card ≤ 2 ^ t.depth` for every such tree. `phase_count` is the induction in the proof of Theorem 1, and `phase` is Lemma 8 with hypothesis `H : ∀ X' Y', 8 * (patterns X' Y').card ≤ 7 * d → Solvable c X' Y'`. `many_subsets` assumes $d >= 3$ and proves the bound $7d\/8$ (through the count $d - |P_(<= U)| + 1$); the sharper $3d\/4$ for $d >= 4$ is not stated in Lean. `stages` is Lemma 5 for an arbitrary starting box, with the iterate `(next P d)^[m] Z`. `V_lower` and `iterate_empty` are Lemma 7(a) and (c) for the boxes obtained from `(X, Y)`; `count_contra` is the final inequality. The family `{x ∈ X' : S ⊆ x}` is written `X'.filter (S ⊆ ·)`. Lemma 3(a) is used inside the proof of `solvable_two_mul` and is not stated separately.

In `Promise.lean`, a witness (`IsWitness P col T q l`) is a list `l` of members of `P` containing `T`, with colours `q` times `false` followed by `q` times `true` (the order is immaterial in the text), whose petals `A \ T` are pairwise disjoint at distinct positions (`List.Pairwise`), so that a pattern equal to `T` may repeat. `greedy` is the greedy choice in the proof of Lemma 10 for arbitrary labels, petals and nonnegative rational weights: if every label is light and each colour has weight greater than $(2q - 1) a$, every sequence of at most $2q$ colours is realised by labels with pairwise disjoint petals. `light_loss` is Lemma 10: if the weights give each colour weight $1\/2$ on the pool and there is no witness with `B + 1` labels of each colour, the light members of `pool.filter (T ⊆ ·)` have weight at most $1 - 1\/(4(B + 1))$. `potential_step` is Lemma 9 for counts, `phases_le` states that a quantity multiplied by at most $1 - a$ per phase, starting at most at $Phi_0$ and still at least $1$ after $k$ phases, has $k a <= ln Phi_0$, and `promise_bits` gives $(k + 1)(2L + 3) <= (8 (B + 1) ln(d\/2) + 1)(2L + 3)$. `rect_disjoint_le` is Lemma 12 for families of subsets of an arbitrary finite set.

In `Layer.lean`, `prefix_test` uses the bound on $W(Z)$ and the size implications of the ordering rather than constructing a sorted list. It proves correctness of the immediate yes, the bound on $norm(z)_1$ on continuation, and, given the coordinate accuracy, the bound on the number of names and the exact equivalence of success and membership. `light_many` assumes nonnegative $V$ with total mass at most $m$ and bounded original frequency on its support; its weak inequality $4 ell >= 3m$ suffices for `shield_step`, which preserves the true label and leaves at most $3m\/4$ possibilities even with an arbitrary answer on a nonlight truth. The sign matrix, covering count and error estimate of Lemma 13, the selection of measures and prefixes, the representative variant and the assembly and communication costs of the layer protocols are not formalized.

*Not formalized.* Corollary 2 (the partition encoding), Proposition 3 (which relies on the separation theorem of \[3\]), Proposition 4 (which relies on the rank–cover bound of \[4, 10\]), the promise example of Section 4 and the many-party remark (whose proof is not given here). From Section 5: the protocol itself as a protocol tree (Steps 1 and 2, its correctness on promised pairs and the assembly of its cost from the lemmas above), Lemma 11, the passage from Lemma 12 to Theorem 5(b), Theorem 5(c), which needs information theory, and Theorem 5(d), which needs Markov's inequality for polynomials and the nuclear norm. These proofs are given in full in the text, except that of the many-party remark.

_Finite checks._ The script `Check.py` uses only the Python standard library and runs in a few seconds. It runs the protocol of Section 3, recursively on every rectangle it reaches, on about $400$ random rectangles (ground sets of $5$ to $10$ elements, families of up to $16$ sets) and a few structured ones, and asserts the trace count, the bounds of Lemma 4, the bound $7d\/8$ after every announcement, Lemma 6, the emptiness of $Z_(2b)$, the phase cost $5b$ and the total bound $30 b^2 + 6$; it checks the trivial protocol, the arithmetic of Lemma 7(c) and of the proof of Theorem 1, the partition encoding and the count $n + 1$ of the promise example. For Section 5 it computes $B$ by brute force and runs the protocol of Section 5.1 with exact integer weights on all $6560$ nonempty coloured lists of subsets of a $3$-element ground set, on $190$ random lists over $4$ and $5$ elements and on the example with repeated empty petals for $n <= 6$: on every promised pair the output is correct, in every branch of every phase the weight lost is at least $alpha$ and the potential drops by the factor $1 - alpha$, and the numbers of phases and bits stay within Theorem 5(a); for $n >= 5$ it confirms that Lemma 10 fails for that example if $B$ is replaced by $1$. It also checks Lemma 12 on all rectangles for $s <= 2$ and on random ones for $s = 3, 4$, the density formula and the derivative identity of Section 5.5 on random matrices in exact arithmetic, and the numerical side conditions. It is not part of any proof.

For Section 7 the script checks every nonempty prefix on promised pairs of several small layers, including ties and positive gaps, and tests both possible answers when the true label is shielded. Separate cases force a false hit on a representative and the very negative shortcut. It uses orthogonal sign columns and modular transmission of floor measurements for small instances; this does not check the asymptotic bit bound of Lemma 13.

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
\[15\] N. Nisan and M. Szegedy. _On the degree of Boolean functions as real polynomials._ Computational Complexity 4(4):301–313, 1994.
