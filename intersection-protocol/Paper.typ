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

*Abstract.* Alice holds a set $x$ from a finite family $X$ and Bob a set $y$ from a finite family $Y$ of finite subsets of a ground set of any size, and both must learn $x inter y$. Let $d$ be the number of distinct sets $x inter y$ over all $(x, y) in X times Y$ and $b = ceil(log_2 d)$. We give a deterministic protocol with at most $30 b^2 + 6$ bits. Nothing depends on the size of the ground set, on the sizes of the sets or on $|X|, |Y|$; the only parameter is the number of possible answers, and $b$ bits are necessary. A polylogarithmic bound $O(b^3)$ already follows from known results (Möbius inversion over the poset of possible answers and the rank–cover bound of Lovász and Saks, Proposition 4); the new part is the optimal exponent $2$, together with an explicit constant. The protocol works in phases, each of which costs at most $5 b$ bits and multiplies the number of possible answers by at most $7\/8$: either some possible answer $U$ contains at least half of the possible answers, and the players announce their traces on $U$, or a sequence of silent stages must end within $2 b$ stages by a counting argument on chains of possible answers. All pairs of $X times Y$ must be allowed inputs: under the promise $|x inter y| <= 1$ there are only $n + 1$ possible answers on an $n$-element ground set, but learning $x inter y$ is as hard as unique disjointness. Encoding a partition into $chi$ monochromatic rectangles as an intersection problem with $d = chi$ shows that the theorem recovers, with a worse constant, the classical $O(log^2 chi)$ bound of Aho, Ullman and Yannakakis, and the near-quadratic separation of Ambainis, Kokainis and Kothari (improving the power-$1.5$ separation of Göös, Pitassi and Watson) shows that the exponent $2$ cannot be lowered. The theorem, with the constant $30 b^2 + 6$, is formalized in Lean 4 with Mathlib together with the equivalence of our cost predicate with the depth of protocol trees;#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/intersection-protocol")] the consequences for partitions, the tightness, the $O(b^3)$ bound from known results and the promise remarks are not (see Section 7).

= Results

Let $Omega$ be a set (of any size) and let $X, Y$ be finite families of finite subsets of $Omega$. Alice receives $x in X$ and Bob receives $y in Y$; every pair in $X times Y$ is a possible input. They communicate by a deterministic protocol, and at the end both must know $x inter y$. Put
$ P = P(X, Y) = {x inter y : x in X, y in Y}, quad d = |P|, quad b = ceil(log_2 d) $
(with $b = 0$ for $d <= 1$). The members of $P$ are the _possible answers_; they are sets, and $d$ counts distinct sets, not their sizes. Write $Dcc(X, Y)$ for the least depth of a protocol tree solving the task (Section 2). Logarithms are to base two.

*Theorem 1.* $b <= Dcc(X, Y) <= 30 b^2 + 6$.

The lower bound holds because the leaves of a protocol tree must carry at least $d$ distinct labels. The theorem concerns the full product $X times Y$; Section 4 shows that it fails badly under a promise on the joint inputs.

_What is new._ A polylogarithmic bound $Dcc(X, Y) = O(log^3 d)$ already follows from known results: Möbius inversion over the poset $P$ shows that every predicate "$x inter y$ lies in an up-set of $P$" has a matrix whose complement has rank at most $d$ and whose ones are covered by at most $d$ rectangles, the rank–cover bound of Lovász and Saks then gives $O(log^2 d)$ bits per predicate, and binary search over a linear extension of $P$ needs $ceil(log d)$ predicates (Proposition 4 in Section 5). The new part of Theorem 1 is the exponent $2$, which is optimal (Proposition 3), and an explicit constant.

_Why the number of answers._ For a general function $F : X times Y -> Z$ no bound in terms of $|Z|$ is possible (equality on $n$ bits has two values and needs $n + 1$ bits). For intersections the only obvious parameters are the size of the ground set, the sizes of the sets, and $|X|, |Y|$, and all of them can be much larger than the number of answers: for instance, if $X$ consists of arbitrary sets all containing a fixed set $A$ and $Y = {A}$, then $d = 1$. Theorem 1 says that, up to squaring, $log d$ is the complexity, whatever the other parameters.

*Corollary 2 (partitions).* Let $F : X times Y -> Z$ be any function whose matrix is partitioned into $chi$ rectangles on each of which $F$ is constant. Then $Dcc(F) <= 30 ceil(log chi)^2 + 6$.

_Proof._ Number the rectangles $R_i = A_i times B_i$, $i = 1, dots, chi$, let the ground set be ${1, dots, chi}$ and map $x |-> hat(x) = {i : x in A_i}$, $y |-> hat(y) = {i : y in B_i}$. Then $hat(x) inter hat(y) = {i : (x, y) in R_i}$ is the singleton of the rectangle containing $(x, y)$, so the encoded families have at most $chi$ possible answers (exactly $chi$ if no rectangle is empty), and learning the answer determines $F(x, y)$. Each player computes his encoding locally. $square$

Corollary 2 recovers, with a worse constant, the classical bound $Dcc(F) = O(log^2 chi(F))$ of Aho, Ullman and Yannakakis \[1\] in terms of the partition number $chi(F)$ (see Section 5). Conversely, the same encoding turns every function into an intersection problem with $d = chi(F)$ whose complexity is at least $Dcc(F)$, so the separations of Section 5 imply:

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

_The promise version fails._ Let $X = Y$ be all subsets of an $n$-element ground set and allow only pairs with $|x inter y| <= 1$. The possible answers are $emptyset$ and the $n$ singletons, so $d = n + 1$; but a protocol learning $x inter y$ on the allowed pairs decides whether $x inter y = emptyset$, that is, unique disjointness, which needs $Omega(n)$ bits even for randomized protocols (Razborov \[8\]; his hard distribution is supported on pairs meeting in at most one element). Where the proof uses the product: in Lemma 6 the crossed pair $(x', y'')$ must be a legal input, and in Lemma 4 Alice's trace is computed through the pair $(x, y_0)$.

_Many parties._ The same argument extends, with the same three ingredients (traces on a large answer, silent stages with tests on the pre-stage box, and the count of Lemma 7 with threshold $1 - 1\/(4p)$), to $p$ parties writing on a blackboard and learning $x_1 inter dots.c inter x_p$ over a product of $p$ families, with cost at most $3 p (2p + 1) b^2 + 3p$. We do not give the proof here; it is not formalized.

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

= Open questions

+ The constants. The proof gives $30 b^2 + 6$. On the small random instances tried in `Check.py` (ground sets of at most $10$ elements) the protocol never used more than $4 b^2$ bits; this is a remark about small instances only. Is $b^2 + O(b)$ achievable?
+ Promises. Theorem 1 needs the full product, and the unique-disjointness example shows that an arbitrary promise destroys it. Which promises (for instance, unions of few product sets) still allow $"polylog"(d)$ bits?
+ Randomized protocols. Is the randomized complexity $O(b)$, or $O(b log b)$?
+ Many parties. Is the dependence $p^2 b^2$ of the remark in Section 4 necessary, and what happens in the number-on-forehead model?
+ Efficiency. Can the players compute their messages in time polynomial in $b$ and the description of their own input, given suitable access to the families?

= Lean formalization

The Lean 4 / Mathlib files (namespace `IntersectionProtocol`) formalize Lemmas 1 to 8 and Theorem 1 with the constant $30 b^2 + 6$. Sets are `Finset α` for an arbitrary type `α` with decidable equality, families are `Finset (Finset α)`, `patterns X Y` is $P(X, Y)$, and `Solvable c X Y` is the inductive predicate of Section 2 (a leaf rule for at most one possible answer and two rules in which Alice or Bob covers his family by two families). `Protocol α` is the type of protocol trees, with `eval` and `depth`. In the few-subsets part, `NA`, `NB`, `silentA`, `silentB` and `next` are $NA_Z$, $NB_Z$, $sil_A$, $sil_B$ and $Z |-> Z'$, with $P$ and $d$ passed as parameters, and `V P j S` is $V_j (S)$. All listed theorems use only `propext`, `Classical.choice` and `Quot.sound` (the file `Axioms.lean` prints them); there is no `sorry`, no added axiom and no `native_decide`.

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
)

*How the statements match.* `main` states `Solvable (30 * (Nat.clog 2 (patterns X Y).card) ^ 2 + 6) X Y`; `Nat.clog 2 d` is $ceil(log_2 d)$ (and $0$ for $d <= 1$). `main_protocol` states the existence of a tree `t` with `t.depth ≤ 30 * b ^ 2 + 6` and `t.eval x y = x ∩ y` for all `x ∈ X`, `y ∈ Y`, and `lower` states `(patterns X Y).card ≤ 2 ^ t.depth` for every such tree. `phase_count` is the induction in the proof of Theorem 1, and `phase` is Lemma 8 with hypothesis `H : ∀ X' Y', 8 * (patterns X' Y').card ≤ 7 * d → Solvable c X' Y'`. `many_subsets` assumes $d >= 3$ and proves the bound $7d\/8$ (through the count $d - |P_(<= U)| + 1$); the sharper $3d\/4$ for $d >= 4$ is not stated in Lean. `stages` is Lemma 5 for an arbitrary starting box, with the iterate `(next P d)^[m] Z`. `V_lower` and `iterate_empty` are Lemma 7(a) and (c) for the boxes obtained from `(X, Y)`; `count_contra` is the final inequality. The family `{x ∈ X' : S ⊆ x}` is written `X'.filter (S ⊆ ·)`. Lemma 3(a) is used inside the proof of `solvable_two_mul` and is not stated separately.

*Not formalized.* Corollary 2 (the partition encoding), Proposition 3 (which relies on the separation theorem of \[3\]), Proposition 4 (which relies on the rank–cover bound of \[4, 10\]), the promise example of Section 4 and the many-party remark (whose proof is not given here). These proofs are given in full in the text, except the last.

_Finite checks._ The script `Check.py` uses only the Python standard library and runs in about a second. It runs the protocol of Section 3, recursively on every rectangle it reaches, on about $400$ random rectangles (ground sets of $5$ to $10$ elements, families of up to $16$ sets) and a few structured ones, and asserts the trace count, the bounds of Lemma 4, the bound $7d\/8$ after every announcement, Lemma 6, the emptiness of $Z_(2b)$, the phase cost $5b$ and the total bound $30 b^2 + 6$; it checks the trivial protocol, the arithmetic of Lemma 7(c) and of the proof of Theorem 1, the partition encoding and the count $n + 1$ of the promise example. It is not part of any proof.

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
\[10\] L. Lovász. _Communication complexity: a survey._ In _Paths, Flows, and VLSI-Layout_, Springer, 1990, 235–265.
