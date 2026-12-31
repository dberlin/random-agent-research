#set document(title: "A partition of the cube into m subcubes can be searched by a decision tree with m^(O(log m)) leaves", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let nx = math.overline($x$)

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[A partition of the cube into $m$ subcubes can be searched \ by a decision tree with $m^(O(log m))$ leaves]

Daniel Berlin \
21 December 2026]

*Abstract.* Let the Boolean cube ${0,1}^n$ be partitioned into $m$ subcubes. There is a decision tree that queries one variable per node and on every input names the cell containing the input, with at most
$ F(m) = product_(j=2)^m j^(1 \/ (j-1)) <= exp((ln m)^2 \/ 2 + 2) = e^2 m^((ln m) \/ 2) $
leaves and depth at most $min(n, m-1)$. Consequently an unsatisfiable hitting formula with $m$ clauses, and more generally every CNF that has a Hitting refutation of size $m$ in the sense of Filmus, Hirsch, Riazanov, Smal and Vinyals \[1\], has a tree-like Resolution refutation of size at most $3 F(m)$. The bound proved in \[1, Theorem 4.2\] is $O(2^(2 log^3 m))$, and the authors write that they do not know whether it can be improved to $m^(O(log m))$. By \[1, Theorem 4.14\] no bound of the form $exp(O((log m)^(2 - eta)))$ with $eta > 0$ is possible, so the power $2$ of the logarithm in the exponent is the right one; the constant $1\/2$ is not known to be optimal. The proof chooses the queried variable by a lemma about product measures: if every variable split the cells badly, there would be a product distribution under which each of the $m$ cells has probability less than $1\/m$. For the weaker task of computing a Boolean function that is constant on every cell, a bound $m^(O(log m))$ follows from a theorem of Ehrenfeucht and Haussler \[2\]; we did not find the bound for the search problem in the literature, and Section 1 says what was searched. The search-tree theorem with its depth bound, both bounds of the estimate of $F$, the consequences for tree-like Resolution, with and without weakening, and the three examples of Section 6 have been formalized in Lean; Theorem 4 below is quoted from \[1\] and is not.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/subcube-partition-search")]

= Results

A _subcube_ of ${0,1}^n$ is the set of points that agree with a partial assignment $T$ of the variables $x_1, dots, x_n$; we identify the subcube with $T$ and say that $T$ _fixes_ the variables in its domain. A _partition of the cube into $m$ subcubes_ is a family $T_1, dots, T_m$ of subcubes such that every point of ${0,1}^n$ lies in exactly one of them. The $T_j$ are the _cells_. A subcube is nonempty, so $m >= 1$, and $n = 0$ is allowed.

A _decision tree_ queries one variable at each internal node and branches on its value; its leaves carry labels. A _search tree_ for the partition is a decision tree with labels in ${1, dots, m}$ such that every input $x$ reaches a leaf whose label $j$ satisfies $x in T_j$. The tree thus computes the index of the cell of $x$. A leaf of a search tree is reached by the inputs in a subcube, and this subcube lies inside one cell. A cell may be cut into several leaves, so the number of leaves can exceed $m$; Section 6 has a partition into $5$ cells that needs $6$ leaves.

Put $F(1) = 1$ and, for $m >= 2$,
$ F(m) = product_(j=2)^m j^(1 \/ (j-1)) = 2 dot 3^(1\/2) dot 4^(1\/3) dots.c m^(1 \/ (m-1)). $
So $F(2) = 2$, $F(3) = 2 sqrt(3) = 3.46...$, $F(4) = 5.49...$ and $F(16) = 131.3...$

*Theorem 1.* Let $n >= 0$ and let $T_1, dots, T_m$ be a partition of ${0,1}^n$ into $m$ subcubes. There is a search tree for the partition with at most $F(m)$ leaves and depth at most $min(n, m-1)$.

*Proposition 2.* For every $m >= 1$,
$ exp((ln m)^2 \/ 2) <= F(m) <= exp((ln m)^2 \/ 2 + 2). $
For $m >= 3$ the upper bound holds with $1.803$ in place of $2$.

So the tree of Theorem 1 has at most $e^2 m^((ln m)\/2) = 2^(0.347 (log_2 m)^2 + 2.89)$ leaves. The lower bound in Proposition 2 concerns the function $F$ only; it shows that the method gives nothing better than $m^((ln m)\/2)$, and it is not a lower bound for search trees.

*Tree-like Resolution.* A _literal_ is a variable $x_i$ or its negation $nx_i$, and a _clause_ is a finite set of literals, read as a disjunction. A tree-like Resolution derivation from a set $Phi$ of clauses is a tree whose nodes are labelled by clauses: a leaf by a clause of $Phi$; a node with one child by a superset of the clause of the child (_weakening_); a node with two children labelled $C in.rev x_i$ and $D in.rev nx_i$ by $(C without {x_i}) union (D without {nx_i})$. Its _size_ is the number of nodes, weakenings included. A _refutation_ of $Phi$ is a derivation of the empty clause.

A sequence $C_1, dots, C_m$ of clauses is an _unsatisfiable hitting formula_ if every total assignment falsifies exactly one of them. The assignments falsifying a clause that is not a tautology form a subcube, so the clauses that can be falsified at all correspond to the cells of a partition of the cube, and conversely the cells of a partition give such a formula: the cell $T$ gives the clause $C_T$ of the literals that are false on $T$. In \[1, Definition 2.1\] a hitting formula is a CNF in which every two clauses contain a pair of contrary literals; an unsatisfiable formula of that kind is an unsatisfiable hitting formula in the present sense. A _Hitting refutation_ of a CNF $Phi$ is an unsatisfiable hitting formula $G$ each of whose clauses contains a clause of $Phi$ \[1, Definition 2.3\]; its size is the number $m$ of clauses of $G$.

*Corollary 3.* (a) Let $T_1, dots, T_m$ be a partition of ${0,1}^n$ into subcubes. The clauses $C_(T_1), dots, C_(T_m)$ have a tree-like Resolution refutation of size at most $3 F(m)$.

(b) An unsatisfiable hitting formula with $m$ clauses has a tree-like Resolution refutation of size at most $3 F(m)$.

(c) Let $Phi$ be a set of clauses in the variables $x_1, dots, x_n$ and let $G$ be an unsatisfiable hitting formula with $m$ clauses, each of which contains a clause of $Phi$. Then $Phi$ has a tree-like Resolution refutation of size at most $3 F(m) <= 3 exp((ln m)^2 \/ 2 + 2)$.

The proof gives $3 L - 1$ nodes for a search tree with $L$ leaves: $L$ axioms, at most $L$ weakenings and $L - 1$ resolution steps. In the system without the weakening rule the same tree gives at most $2 L - 1$ nodes (Section 5).

*What was known.* Hitting formulas were introduced by Iwama \[3\], who observed that their satisfiability can be decided by counting; see also Kullmann \[4\]. Peitl and Szeider \[5\] asked whether they are hard for Resolution. Filmus, Hirsch, Riazanov, Smal and Vinyals \[1\] made them a proof system and proved the following.

- \[1, Theorem 4.2\]: a CNF with a Hitting refutation of size $m$ has a tree-like Resolution refutation of size $O(2^(2 log^3 m))$. The proof queries, in a narrowest clause, the variable that conflicts with the most other clauses; this removes a fraction $1 \/ log m$ of the clauses on one branch and one clause on the other. Their Remark 4.3 counts the leaves as $n^(O(log^2 m))$.
- After the proof of their Proposition 4.4, in Section 4.1, the authors say of this simulation: "we do not know whether it can be improved to $m^(O(log m))$".
- \[1, Theorem 4.14\], restated as Theorem 4 below: the simulation cannot be polynomial.

Corollary 3(c) gives the bound $m^(O(log m))$, with $3 e^2 m^((ln m)\/2)$.

*Theorem 4* (\[1, Theorem 4.14\]; quoted, not proved here and not part of the Lean formalization). For every $epsilon > 0$ there is a sequence of unsatisfiable hitting formulas $G_t$ with $2^(tilde(O)(t))$ clauses of width at most $tilde(O)(t)$ such that every tree-like Resolution refutation of $G_t$ has size $2^(tilde(Omega)(t^(2-epsilon)))$.

Here $tilde(O)$ and $tilde(Omega)$ hide factors polylogarithmic in $t$. Suppose that for some $eta > 0$ and $c$ every unsatisfiable hitting formula with $m$ clauses had a tree-like refutation of size $exp(c (ln m)^(2-eta))$. For $G_t$ with $epsilon = eta\/2$ this size would be $exp(t^(2-eta) (log t)^(O(1)))$, which is less than $2^(tilde(Omega)(t^(2 - eta\/2)))$ for large $t$. So the exponent $(ln m)^2$ of Corollary 3 cannot be replaced by $(ln m)^(2-eta)$. Theorem 4 does not give a lower bound $exp(c (ln m)^2)$ with a constant $c > 0$; between the two bounds there remains a factor $(ln m)^(o(1))$ in the exponent. The lower bound of \[1\] is obtained by composing with parities a function of Ambainis, Kokainis and Kothari \[6\] whose randomized query complexity is nearly the square of its unambiguous certificate complexity.

*Related bounds that do not give Theorem 1.* We list the classical results that are closest, and say for each why it does not give the theorem.

_Boolean functions that are constant on the cells._ Ehrenfeucht and Haussler \[2\] proved, in the form quoted in \[1, Theorem 4.1\], that a function $f$ of $n$ variables whose zeros and ones are covered by DNFs with $r$ and $s$ terms has a decision tree with at most $2 (r s n)^(log(r+s)+1)$ leaves. Colour the cells of a partition with two colours and let $f$ be the colour of the cell. Then $r + s = m$. A partition into $m >= 2$ subcubes, written as a hitting formula, is minimally unsatisfiable, so by a lemma of Tarsi \[7\] its cells fix at most $m - 1$ variables in total. Hence $f$ has a decision tree with $m^(O(log m))$ leaves. This tree computes the colour and not the cell: one of its leaves may meet many cells of the same colour. Splitting the cells into halves and repeating inside every leaf multiplies the sizes of about $log_2 m$ such trees and gives $2^(O(log^3 m))$ again. A refutation of a hitting formula must name the falsified clause, so it needs the search problem. Jukna, Razborov, Savický and Wegener \[8\] show that the quasi-polynomial bound of this kind cannot be made polynomial for functions with small DNF and CNF, and Savický \[9\] separates decision tree size from the size of a partition into subcubes on which the function is constant, with the iterated function used again in \[10\].

_Depth and width._ The results on partition numbers and unambiguous certificates of Göös, Pitassi and Watson \[11\], Ambainis, Kokainis and Kothari \[6\], Kothari, Racicot-Desloges and Santha \[10\] and Balodis, Ben-David, Göös, Jain and Kothari \[12\] concern, on the side of decision trees, the depth of a tree for a Boolean function and the largest number of variables fixed by a cell, not the number of cells. The classical upper bound of this kind does solve the search problem: if every cell fixes at most $w$ variables, query all variables of one cell; every other cell that survives has lost a fixed variable, so depth $w^2$ and $2^(w^2)$ leaves suffice. This gives $m^(O(log m))$ only when all cells fix $O(log m)$ variables. In general no bound on the depth in terms of $log m$ exists: the partition of Section 6(b) has $n + 1$ cells and needs depth $n$. In communication complexity a partition of a matrix into $m$ rectangles can be searched with $O(log^2 m)$ bits by the halving argument of Aho, Ullman and Yannakakis \[13\]; a protocol is not a decision tree and does not give a Resolution refutation.

*Search of the literature.* In December 2026 we searched for the bound of Theorem 1 and of Corollary 3 under the names subcube partition, disjoint cover, unambiguous DNF and hitting formula or hitting clause-set, around the works \[1\]–\[14\], and for work after \[1\] that mentions its simulation. We read Sections 2.2 and 4.1 of \[1\] and the proof of its Theorem 4.14 in full; of the other works we saw at most abstracts, single passages, or descriptions in other papers, and the report \[9\] could not be opened. We did not find a bound $m^(O(log m))$ on the size of a search tree for a partition into $m$ subcubes, or on the tree-like Resolution size of hitting formulas, and we did not find a later paper that answers the sentence of \[1\] quoted above. This is a report of a search and not a proof of priority.

*How the proof works.* A query to $x_i$ at a node with $M$ cells leaves $M - b$ cells if the answer is $0$ and $M - a$ cells if it is $1$, where $a$ and $b$ are the numbers of cells that fix $x_i$ to $0$ and to $1$. With $q = M^(-1\/(M-1))$ the function $F$ satisfies $F(M - a) <= q^a F(M)$, so it suffices to find a variable with $q^a + q^b <= 1$. Suppose there is none. Then for every variable one can choose a probability for $x_i = 0$ that is less than $q^b$ while the probability of $x_i = 1$ is less than $q^a$. Under the product of these distributions a cell has probability less than $q$ to the number of pairs of a variable it fixes and another cell that fixes it the other way. Every other cell conflicts with it somewhere, so this number is at least $M - 1$ and the probability is less than $q^(M-1) = 1\/M$. The $M$ cells cannot then have total probability $1$. The measure is used only to prove that a good variable exists; the tree is deterministic.

_Affine partitions._ Braulov, Filmus and Smal \[15, Theorem 9.1\] prove that a partition into $m$ nonempty affine subspaces admits a parity decision tree with $2^(O(log^3 m))$ leaves. Their Corollary 9.4 gives a simulation of affine Hitting by tree-like Resolution with parity queries. Theorem 1 here uses only coordinate queries and gives a smaller exponent, but requires subcubes. In particular, the product measure in Lemma 5 does not allow arbitrary biases on dependent linear forms.

= The split lemma

Let $T_1, dots, T_M$ be a partition of ${0,1}^n$ into subcubes. For a variable $x_i$ and $beta in {0,1}$ let $c_i (beta)$ be the number of cells that fix $x_i$ to $beta$. Two cells _conflict_ at $x_i$ if they fix it to different values.

*Lemma 5 (split).* Let $M >= 2$ and let $q$ be a real number with $0 < q <= 1$ and $q^(M-1) <= 1\/M$. There is a variable $x_i$ with
$ q^(c_i (0)) + q^(c_i (1)) <= 1. $

*Proof.* First, any two distinct cells $T_j$, $T_k$ conflict at some variable. Otherwise the union of the two partial assignments is a partial assignment, and any point extending it lies in both cells.

Suppose that $q^(c_i (0)) + q^(c_i (1)) > 1$ for every $i$. For every $i$ put
$ w_i (beta) = (1 - q^(c_i (beta)) + q^(c_i (1 - beta))) \/ 2, quad beta in {0,1}. $
Then $w_i (0) + w_i (1) = 1$. Since $q^(c_i (beta)) <= 1$ we have $w_i (beta) > 0$, and the assumption gives $1 - q^(c_i (beta)) < q^(c_i (1-beta))$, hence
$ 0 < w_i (beta) < q^(c_i (1 - beta)). $
Let $mu$ be the product measure on ${0,1}^n$ under which $x_i = beta$ has probability $w_i (beta)$, independently for the different $i$. For a cell $T$ that fixes the variables $x_i$, $i in D$, to the values $T(i)$,
$ mu(T) = product_(i in D) w_i (T(i)) < product_(i in D) q^(c_i (1 - T(i))) = q^(N(T)), quad N(T) = sum_(i in D) c_i (1 - T(i)). $
The inequality is strict because $D$ is not empty: a cell that fixes no variable is the whole cube and would meet the other cells. The number $N(T)$ counts the pairs of a variable $x_i$ fixed by $T$ and a cell that conflicts with $T$ at $x_i$. Each of the $M - 1$ other cells conflicts with $T$ somewhere, so $N(T) >= M - 1$, and $q <= 1$ gives $mu(T) < q^(M-1) <= 1\/M$. The cells partition the cube, so $1 = sum_j mu(T_j) < M dot 1\/M$, a contradiction. $square$

For $M = 2$ and $q = 1\/2$ the two cells are the halves $x_i = 0$ and $x_i = 1$ of the cube and the inequality of the lemma is an equality. The lemma uses that the cells cover the cube; Section 6(a) has four pairwise disjoint subcubes for which its conclusion fails.

= Proof of Theorem 1

For $M >= 2$ put $q_M = M^(-1\/(M-1))$, so that $0 < q_M < 1$ and $q_M^(M-1) = 1\/M$.

*Lemma 6.* (a) The function $h(x) = ln x \/ (x - 1)$ is decreasing on $(1, infinity)$. (b) For $M >= 2$ and $0 <= a <= M - 1$ we have $F(M - a) <= q_M^a F(M)$. (c) If $M >= 2$, $1 <= a, b <= M - 1$ and $q_M^a + q_M^b <= 1$, then $F(M - a) + F(M - b) <= F(M)$.

*Proof.* (a) The derivative of $h$ is $(1 - 1\/x - ln x) \/ (x-1)^2$, and $ln x >= 1 - 1\/x$ for $x >= 1$. (b) By definition $F(M) \/ F(M - a) = product_(j = M-a+1)^M j^(1\/(j-1)) = product_j e^(h(j))$. All $j$ in the product are at most $M$, so by (a) every factor is at least $e^(h(M)) = M^(1\/(M-1)) = q_M^(-1)$, and there are $a$ factors. (c) follows from (b). $square$

We prove the following statement by induction on $M$: _if the subcubes $T_1, dots, T_M$ partition ${0,1}^n$ and fix, in total, variables from a set $V$ only, then there is a search tree with at most $F(M)$ leaves and depth at most $min(abs(V), M - 1)$._ Theorem 1 is the case $V = {x_1, dots, x_n}$.

If $M = 1$, the single cell contains every point, and a tree consisting of one leaf labelled with it has $1 = F(1)$ leaf and depth $0$.

Let $M >= 2$. By Lemma 5 with $q = q_M$ there is a variable $x_i$ with $q_M^a + q_M^b <= 1$, where $a = c_i (0)$ and $b = c_i (1)$. Since $q_M^0 = 1$ and $q_M > 0$, both $a$ and $b$ are at least $1$; in particular $x_i in V$. Also $a + b <= M$, so $a, b <= M - 1$. The tree queries $x_i$.

Consider the answer $x_i = 0$. The $b$ cells that fix $x_i$ to $1$ contain no point with $x_i = 0$. Each of the other $M - b$ cells meets the half-cube $x_i = 0$, and its intersection with the half-cube is the subcube obtained by removing $x_i$ from the partial assignment. Identify the half-cube with ${0,1}^(n-1)$. The $M - b$ restricted cells partition it: a point of the half-cube lies in exactly one cell of the original partition, and that cell does not fix $x_i$ to $1$. They fix variables from $V without {x_i}$ only, and $1 <= M - b <= M - 1$. By the induction hypothesis there is a search tree for them with at most $F(M - b)$ leaves and depth at most $min(abs(V) - 1, M - b - 1)$. Its labels are indices of original cells, and an input with $x_i = 0$ that lies in a restricted cell lies in the original cell. The answer $x_i = 1$ is treated in the same way, with $M - a$ cells.

The tree so obtained is a search tree for $T_1, dots, T_M$. By Lemma 6(c) it has at most $F(M - b) + F(M - a) <= F(M)$ leaves. Its depth is at most $1 + min(abs(V) - 1, M - 2) = min(abs(V), M - 1)$. $square$

*Remark (choosing the variable).* The proof is a greedy procedure: at a node with $M$ remaining cells, query a variable that minimizes $q_M^(c_i (0)) + q_M^(c_i (1))$. The number $q_M$ is irrational for $M >= 3$, and we do not discuss here how to decide the inequality $q_M^a + q_M^b <= 1$ exactly, or the running time.

= The estimate of $F$

*Proof of Proposition 2.* We have $ln F(m) = sum_(j=2)^m ln j \/ (j - 1)$. For $m = 1$ and $m = 2$ the claims are $1 <= 1 <= e^2$ and $e^(0.24...) <= 2 <= e^(2.24...)$. Let $m >= 3$ and write
$ ln F(m) = sum_(j=2)^m (ln j) / j + sum_(j=2)^m (ln j) / (j (j-1)). $

_Second sum._ Let $t_j = (ln(j+1) + 1) \/ j$. For $j >= 2$,
$ t_(j-1) - t_j = (j ln j - (j-1) ln(j+1) + 1) / (j (j-1)) >= (ln j) / (j(j-1)), $
because $(j - 1)(ln(j+1) - ln j) <= (j-1)\/j <= 1$. Summing, the second sum is at most $t_1 - t_m <= t_1 = 1 + ln 2$.

_First sum._ The function $ln x \/ x$ is decreasing for $x >= e$. For $j >= 4$ the interval $[j-1, j]$ lies in $[e, infinity)$, so $ln j \/ j <= integral_(j-1)^j (ln x \/ x) dif x$, and
$ sum_(j=4)^m (ln j) / j <= integral_3^m (ln x) / x dif x = ((ln m)^2 - (ln 3)^2) / 2. $
Together,
$ ln F(m) <= (ln m)^2 / 2 + (ln 2)/2 + (ln 3)/3 - (ln 3)^2 / 2 + 1 + ln 2 = (ln m)^2 / 2 + 1.8024... $

_Lower bound._ For $j >= 3$ we have $ln j \/ j >= integral_j^(j+1) (ln x \/ x) dif x$, so
$ ln F(m) >= ln 2 + sum_(j=3)^m (ln j) / j >= ln 2 + ((ln m)^2 - (ln 3)^2) / 2 >= (ln m)^2 / 2, $
as $ln 2 = 0.693...$ and $(ln 3)^2 \/ 2 = 0.603...$ $square$

Numerically, $ln F(m) - (ln m)^2 \/ 2$ is $0.45$ at $m = 2$ and $1.1849$ at $m = 10^6$, and it is at most $1.1850$ for all $m <= 10^6$ (`Check.py`).

= Tree-like Resolution

For a partial assignment $rho$ let $C_rho$ be the clause of all literals that $rho$ makes false: it contains $x_i$ if $rho$ fixes $x_i$ to $0$ and $nx_i$ if $rho$ fixes $x_i$ to $1$. A total assignment falsifies $C_rho$ exactly when it lies in the subcube $rho$. If a clause $C$ is falsified by every point of the subcube $rho$, then $C subset.eq C_rho$: for a literal of $C$ whose variable $rho$ does not fix, some point of $rho$ makes it true, and a literal whose variable is fixed by $rho$ must be made false by $rho$.

*Lemma 7.* Let $Phi$ be a set of clauses and let $t$ be a decision tree with $L$ leaves whose leaves are labelled by clauses of $Phi$, such that every total assignment $x$ falsifies the clause at the leaf reached by $x$. Then $Phi$ has a tree-like Resolution refutation with at most $3 L - 1$ nodes.

*Proof.* We show, for every partial assignment $rho$ and every decision tree $t$ with $L$ leaves labelled by clauses of $Phi$ such that every $x$ in the subcube $rho$ falsifies the clause at the leaf of $t$ reached by $x$: there is a derivation of $C_rho$ from $Phi$ with at most $3 L - 1$ nodes. The lemma is the case of the empty assignment, for which $C_rho = emptyset$.

If $t$ is a leaf with clause $C in Phi$, then $C subset.eq C_rho$ by the remark above, and the axiom $C$ followed by one weakening is a derivation with $2 = 3 dot 1 - 1$ nodes.

Let $t$ query $x_i$, with subtrees $t_0$, $t_1$ having $L_0 + L_1 = L$ leaves. If $rho$ fixes $x_i$ to $beta$, the inputs in $rho$ continue in $t_beta$, and the induction hypothesis for $rho$ and $t_beta$ gives a derivation of $C_rho$ with at most $3 L_beta - 1$ nodes. Otherwise let $rho_beta$ be $rho$ extended by $x_i = beta$. The induction hypothesis gives derivations of $C_(rho_0) = C_rho union {x_i}$ and of $C_(rho_1) = C_rho union {nx_i}$ with at most $3 L_0 - 1$ and $3 L_1 - 1$ nodes. Neither $x_i$ nor $nx_i$ is in $C_rho$, so resolving the two clauses on $x_i$ gives $C_rho$, with at most $3 L - 1$ nodes in total. $square$

A decision tree as in Lemma 7 solves the _falsified clause search problem_ of $Phi$; the correspondence between such trees and tree-like refutations is standard, see \[14\] and \[1, proof of Theorem 4.7\]. If the weakening rule is not available, the same induction gives a derivation of some subclause of $C_rho$ with at most $2 L - 1$ nodes: a leaf is an axiom, and at a query to $x_i$ one resolves the two derived clauses if the first contains $x_i$ and the second contains $nx_i$, and otherwise keeps a clause that lacks its literal of $x_i$.

*Proof of Corollary 3.* (a) Take a search tree for the partition with $L <= F(m)$ leaves from Theorem 1 and label a leaf that names the cell $T_j$ by the clause $C_(T_j)$. An input $x$ reaching this leaf lies in $T_j$ and falsifies $C_(T_j)$. By Lemma 7 with $Phi = {C_(T_1), dots, C_(T_m)}$ there is a refutation with at most $3 L - 1 <= 3 F(m)$ nodes.

(b) and (c). Let $G = (C_1, dots, C_m)$ be an unsatisfiable hitting formula each of whose clauses contains a clause of $Phi$; for (b) take $Phi = {C_1, dots, C_m}$. Let $S$ be the set of indices $j$ such that some assignment falsifies $C_j$. For $j in S$ the clause $C_j$ is not a tautology, and the assignments falsifying it form a subcube $T_j$. Every total assignment falsifies exactly one clause of $G$, so the subcubes $T_j$, $j in S$, partition the cube. Theorem 1 gives a search tree with at most $F(abs(S)) <= F(m)$ leaves; $F$ is nondecreasing because every factor $j^(1\/(j-1))$ is at least $1$. Label the leaf that names $T_j$ by a clause $C'_j in Phi$ with $C'_j subset.eq C_j$. An input reaching it falsifies $C_j$ and hence $C'_j$. Apply Lemma 7. $square$

= Limits and open problems

*Examples.* (a) _The split lemma needs a cover._ Take six variables $x_(u v)$, one for each pair $u < v$ of elements of ${1,2,3,4}$, and for $j in {1,2,3,4}$ let $T_j$ fix $x_(j v)$ to $0$ for $v > j$ and $x_(u j)$ to $1$ for $u < j$. Each $T_j$ fixes three variables, two of them conflict at exactly one variable, and together they contain $32$ of the $64$ points. Every variable is fixed to $0$ by one cell and to $1$ by one cell, and with $M = 4$ we get $2 q_4 = 2 dot 4^(-1\/3) = 1.26 > 1$. So Lemma 5 does not extend to pairwise disjoint subcubes that do not cover the cube.

(b) _The depth bound is attained._ The cells $x_1 = 1$; $x_1 = 0, x_2 = 1$; $dots$; $x_1 = dots = x_(n-1) = 0, x_n = 1$; $x_1 = dots = x_n = 0$ partition ${0,1}^n$ into $m = n + 1$ subcubes. A leaf reached by the all-zero input lies in the last cell, which is a single point, so all $n$ variables are queried on this input. Here $min(n, m-1) = n$ is the exact depth, and the number of leaves is $m$.

(c) _More leaves than cells._ The five subcubes 00\*, \*10, 1\*1, 011, 100, written as strings $x_1 x_2 x_3$ with \* for a free variable, partition ${0,1}^3$. Every variable is fixed to each value by two cells, so every first query cuts a cell, and the smallest search tree has $6$ leaves.

*Small cases.* `Check.py` enumerates all $89512$ partitions of ${0,1}^4$ into subcubes, and all partitions of smaller cubes. For each it computes the minimum number of leaves of a search tree. The largest minimum among partitions of ${0,1}^4$ into $m$ subcubes is
$ 1, 2, 3, 4, 6, 7, 8, 12, 12, 12, 12, 13, 14, 14, 15, 16 quad "for" m = 1, dots, 16, $
against $F(5) = 8.2$, $F(8) = 21.9$ and $F(16) = 131.3$. These numbers say nothing about large $m$.

*Covers with overlap.* The method extends to covers in which a point may lie in several subcubes. The following statement is not formalized. Its bound for $r = 1$ is weaker than Theorem 1.

*Proposition 8.* Let $m >= 2$ and $r >= 1$, and let $T_1, dots, T_m$ be subcubes of ${0,1}^n$, not necessarily distinct, such that every point lies in at least one and in at most $r$ of them. There is a decision tree that on every input $x$ names an index $j$ with $x in T_j$ and has at most
$ (m sum_(j=0)^r binom(m, j))^(4 ln m) $
leaves.

*Proof.* Work with a family of subcubes of a cube, indexed by a subset of ${1, dots, m}$, that covers the cube with multiplicity at most $r$; restricting to a half-cube and discarding members keeps the indices. Call a set of indices _compatible_ if the corresponding subcubes have a common point; the empty set is compatible. Let $M$ be the number of members, $P$ the number of compatible sets and $d = 4 ln m$ with the original $m$. We show by induction on $M$ that $(M P)^d$ leaves suffice. Initially $P <= sum_(j <= r) binom(m, j)$, since a compatible set has at most $r$ elements.

If some member fixes no variable, it is the whole cube and one leaf suffices. Otherwise, if some variable is fixed to one value $beta$ only, discard all members that fix it. The rest still covers: a point with $x_i = 1 - beta$ is covered by a member that does not fix $x_i$, and this member also contains the point with $x_i$ flipped. Neither $M$ nor $P$ increases. Repeat until one member is the whole cube or every variable that is fixed at all is fixed to both values by some members; in the second case $M >= 2$.

After a query to $x_i$ with answer $beta$, the members fixing $x_i$ to $1 - beta$ disappear, and a set of surviving members is compatible in the half-cube exactly when it was compatible before, because a common point can be moved to $x_i = beta$. So the new value of $P$ is the number of compatible sets none of whose members fixes $x_i$ to $1 - beta$. For a variable $x_i$ let $alpha_i (beta)$ be the fraction of compatible sets that have a member fixing $x_i$ to $beta$; a compatible set cannot have members of both kinds. For a member $T$ let $p_T$ be the fraction of compatible sets containing $T$. Adding $T$ is a bijection from the compatible sets $A in.rev.not T$ with $A union {T}$ compatible onto the compatible sets containing $T$, so the fraction of compatible sets $A$ for which $A union {T}$ is not compatible is $1 - 2 p_T$.

_Case 1: some $p_T >= 1\/4$._ Query a variable $x_i$ fixed by $T$. On the answer that disagrees with $T$ all compatible sets containing $T$ disappear, so $P$ is multiplied by at most $3\/4$. On the other answer at least one member disappears, because $x_i$ is fixed to both values. In both cases there are fewer members. By induction the number of leaves is at most $(M P)^d$ times
$ (3/4)^d + (1 - 1/M)^d <= e^(-d\/4) + 1 - 1/M = 1/m + 1 - 1/M <= 1, $
using $d >= 1$ and $M <= m$.

_Case 2: all $p_T < 1\/4$._ Suppose $M^(-2 alpha_i (0)) + M^(-2 alpha_i (1)) > 1$ for every variable that is fixed by some member. As in Lemma 5 choose a product measure with $mu(x_i = beta) < M^(-2 alpha_i (1 - beta))$ for these variables. For a member $T$, a compatible set $A$ with $A union {T}$ not compatible has a member that conflicts with $T$ at some variable fixed by $T$, so the sum over the variables fixed by $T$ of $alpha_i (1 - T(i))$ is at least $1 - 2 p_T > 1\/2$, and $mu(T) < M^(-1)$. Then the $M$ members cannot cover the cube. Hence some variable has $M^(-2 alpha_i (0)) + M^(-2 alpha_i (1)) <= 1$. Both $alpha_i (0)$ and $alpha_i (1)$ are positive, so both answers remove a member. Querying it multiplies $P$ by $1 - alpha_i (1)$ and $1 - alpha_i (0)$, and since $d >= 2 ln M$,
$ (1 - alpha_i (1))^d + (1 - alpha_i (0))^d <= e^(-d alpha_i (1)) + e^(-d alpha_i (0)) <= M^(-2 alpha_i (1)) + M^(-2 alpha_i (0)) <= 1. quad square $

By Lemma 7, which does not use disjointness, a CNF with $m >= 2$ clauses, none of them a tautology, such that every total assignment falsifies at least one and at most $r$ of them has a tree-like Resolution refutation of size at most $3 (m sum_(j <= r) binom(m,j))^(4 ln m) = exp(O(r log^2 m))$. For such formulas \[1, Proposition 4.4\] gives a refinement to a hitting formula whose size is bounded in terms of $m$, $r$ and the number of variables.

*Problem 1.* Let $L(m)$ be the least number such that every partition of a cube into $m$ subcubes has a search tree with at most $L(m)$ leaves. Theorem 1 gives $ln L(m) <= (ln m)^2 \/ 2 + 2$, and Theorem 4, with the standard fact that a tree-like refutation of size $s$ yields a decision tree with at most $s$ leaves for the falsified clause search problem \[14\], gives $ln L(m) >= (ln m)^(2 - epsilon)$ for every $epsilon > 0$ and infinitely many $m$. Is $ln L(m) >= c (ln m)^2$ for a constant $c > 0$, and what is the best constant?

*Problem 2.* Do unsatisfiable hitting formulas have Resolution refutations of polynomial size when the refutation may be a directed acyclic graph? This is asked in \[1, Section 1.2\] and \[5\]. The method of this paper builds trees and gives nothing beyond Corollary 3.

*Problem 3.* Is the dependence on $r$ in Proposition 8 necessary? The exponent there is of order $r log^2 m$.

= Lean formalization

The Lean 4 development, built on Mathlib, checks Theorem 1, Proposition 2 (both bounds and the constant $1.803$), Corollary 3, Lemmas 5, 6 and 7, the variant of Lemma 7 without weakening, and the three examples of Section 6. Each headline depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

*Formal statements.* All names are in the namespace `SubcubeSearch`.

#show raw: set text(size: 7.6pt)
#table(
  columns: (1.9fr, 3.6fr, 2fr),
  stroke: 0.4pt,
  inset: 5pt,
  [*Statement*], [*Lean theorem*], [*File*],
  [Theorem 1], [`exists_search_tree_depth`], [`Headline.lean`],
  [Theorem 1 without the depth], [`exists_search_tree`], [`Headline.lean`],
  [Proposition 2, upper bound], [`F_le_exp`], [`Headline.lean`],
  [Proposition 2, lower bound], [`exp_le_F`], [`Estimate.lean`],
  [Proposition 2, constant $1.803$ for $m >= 3$], [`F_le_exp_1803`], [`Estimate.lean`],
  [Proposition 2, all three bounds], [`F_bounds`], [`Estimate.lean`],
  [Theorem 1 with Proposition 2], [`exists_search_tree_exp`], [`Headline.lean`],
  [Corollary 3(a)], [`exists_refutation_of_partition`], [`Resolution.lean`],
  [Corollary 3(b)], [`exists_refutation_of_hitting`], [`Resolution.lean`],
  [Corollary 3(c)], [`exists_refutation_of_hitting_refutation`, \ `exists_refutation_of_hitting_refutation_exp`], [`HittingRefutation.lean`],
  [Lemma 5], [`exists_split`, `exists_conflict`, `sum_cell`], [`Split.lean`],
  [Lemma 6], [`log_div_sub_one_anti`, `F_sub_le`, `F_split_le`], [`Numeric.lean`],
  [The induction of Section 3], [`exists_tree_aux`, `restrict_partition`], [`Tree.lean`],
  [Section 4], [`sumA_le`, `sumB_le`, `sum_log_le`, `F_le_exp'`], [`Numeric.lean`],
  [Lemma 7], [`exists_refutation_of_tree`, `exists_deriv_of_tree`], [`Resolution.lean`],
  [Lemma 7 without weakening (Section 5)], [`exists_deriv_of_tree_noWeaken`, \ `exists_refutation_of_tree_noWeaken`], [`NoWeakening.lean`],
  [Corollary 3(a), (b) without weakening, size $<= 2 F(m)$], [`exists_refutation_of_partition_noWeaken`, \ `exists_refutation_of_hitting_noWeaken`], [`NoWeakening.lean`],
  [Hitting formulas in the sense of \[1\] satisfy `IsUnsatHitting`], [`isUnsatHitting_of_hitting`], [`NoWeakening.lean`],
  [Example (a)], [`example_a`], [`Examples.lean`],
  [Example (b)], [`example_b_partition`, `example_b_depth`, `example_b_tree`], [`Examples.lean`],
  [Example (c)], [`example_c`, `minLeaves_le`], [`Examples.lean`],
  [Soundness of the Resolution system], [`Deriv.sound`, `Deriv.unsat_of_refutation`], [`Resolution.lean`],
)

#show raw: set text(size: 8.8pt)
*Definitions.* `Basic.lean`: `Term n` is `Fin n → Option Bool`, a partial assignment; `Sat x T` says that the point `x : Fin n → Bool` lies in the subcube `T`; `IsPartition cells`, for `cells : Fin m → Term n`, says that for every `x` there is exactly one `j` with `Sat x (cells j)`. `DTree n L` is the type of binary trees whose internal nodes carry a variable in `Fin n` and whose leaves carry a label in `L`, with `eval`, `leaves` and `depth`. `F m` is the product over `Finset.Icc 2 m` of `(j : ℝ) ^ (1 / ((j : ℝ) - 1))`. The statement of `exists_search_tree_depth` is: for all `n`, `m` and `cells : Fin m → Term n` with `IsPartition cells` there is `t : DTree n (Fin m)` with `Sat x (cells (t.eval x))` for all `x`, `(t.leaves : ℝ) ≤ F m` and `t.depth ≤ min n (m - 1)`. The statement of `F_le_exp` is `F m ≤ Real.exp ((Real.log m) ^ 2 / 2 + 2)` for `1 ≤ m`.

`Resolution.lean`: a literal is a pair in `Fin n × Bool`, with `(i, true)` for $x_i$ and `(i, false)` for $nx_i$; `Clause n` is `Finset (Fin n × Bool)`; `Satisfies x C` says that some literal of `C` is true under `x`. `Deriv Φ C`, for `Φ : Set (Clause n)`, is the inductive type of tree-like derivations of `C` with the constructors `ax`, `weaken` and `res` of Section 1, and `Deriv.size` counts all nodes. `blocker T` is $C_T$. `IsUnsatHitting cl`, for `cl : Fin m → Clause n`, says that for every `x` there is exactly one `j` with `¬ Satisfies x (cl j)`. The statement of `exists_refutation_of_hitting_refutation` is: for `Φ : Set (Clause n)` and `G : Fin m → Clause n` with `IsUnsatHitting G` such that every `G j` has a subset in `Φ`, there is `d : Deriv Φ ∅` with `(d.size : ℝ) ≤ 3 * F m`. Lemma 7 is stated as `d.size + 1 ≤ 3 * t.leaves`.

`Estimate.lean`: `exp_le_F` is `Real.exp ((Real.log m) ^ 2 / 2) ≤ F m` for `1 ≤ m`, and `F_le_exp_1803` is `F m ≤ Real.exp ((Real.log m) ^ 2 / 2 + 1.803)` for `3 ≤ m`. `NoWeakening.lean`: `d.NoWeaken` says that the derivation `d` uses no `weaken` step; `exists_deriv_of_tree_noWeaken` gives, under the hypotheses of Lemma 7 for a subcube $rho$, a clause `C ⊆ blocker ρ` and `d : Deriv Φ C` with `d.NoWeaken` and `d.size + 1 ≤ 2 * t.leaves`; `exists_refutation_of_tree_noWeaken` is the case of the whole cube, with `C = ∅`. `IsHittingFormula cl` says that any two distinct clauses contain complementary literals, and `isUnsatHitting_of_hitting` derives `IsUnsatHitting cl` from it and unsatisfiability. `Examples.lean`: `example_a` states, for the four cells of Example (a) on `Fin 6`, that each fixes three variables, two distinct cells conflict at exactly one variable, the cells are pairwise disjoint and contain $32$ points, they do not form a partition, every variable is fixed to each value by one cell, `qOf 4 ^ 3 = 1 / 4` and `1 < qOf 4 ^ c_i(0) + qOf 4 ^ c_i(1)` for every variable; `example_b_partition` says that the $n + 1$ cells of Example (b) partition the cube, `example_b_depth` that every search tree for them has depth at least $n$, and `example_b_tree` that one has $n + 1$ leaves and depth $n$; `example_c` says that the five cells of Example (c) partition ${0,1}^3$, every variable is fixed to each value by two cells, some search tree has $6$ leaves and every search tree has at least $6$ leaves. The last claim is proved with `minLeaves`, a recursive lower bound on the number of leaves (`minLeaves_le`), evaluated by the kernel.

*Differences from the text.* In `exists_tree_aux` the cells are indexed by an arbitrary type, the cells in play are those with index in a finite set `S`, and the induction is on the number of elements of `S`. After a query the variable is erased from the surviving cells, which then partition the whole cube ${0,1}^n$ again, in place of the half-cube of Section 3; the set $V$ is a `Finset (Fin n)` outside which all cells are free. The measure of Lemma 5 appears as the weights $w_i (beta)$ and a sum over all points. A `DTree` may query a variable more than once, which is why Lemma 7 treats that case. Tautological clauses are allowed in `IsUnsatHitting`; they are never the falsified clause.

*Scope.* Theorem 4 is quoted from \[1\] and is not formalized. Not formalized either: the derivation of a decision tree for a two-colouring from \[2\] and \[7\] in Section 1; the table of small cases in Section 6; and Proposition 8. The script `Check.py` checks, for all partitions of ${0,1}^n$ with $n <= 4$ and for $26000$ random partitions with $5 <= n <= 7$, the inequality of Lemma 5 at every node of the tree of Section 3 and the two bounds of Theorem 1 for that tree, computes the optimal trees, evaluates $F$ for $m <= 10^6$, and checks the three examples. It uses floating-point arithmetic with a tolerance of $10^(-9)$ and is not part of any proof.

= References

\[1\] Y. Filmus, E. A. Hirsch, A. Riazanov, A. Smal and M. Vinyals. #link("https://arxiv.org/abs/2302.06241")[_Proving unsatisfiability with hitting formulas._] ITCS 2024, LIPIcs 287, article 48. Cited from arXiv:2302.06241v2. \
\[2\] A. Ehrenfeucht and D. Haussler. #link("https://doi.org/10.1016/0890-5401(89)90001-1")[_Learning decision trees from random examples._] Information and Computation 82(3), 1989, pp. 231–246. \
\[3\] K. Iwama. #link("https://doi.org/10.1137/0218026")[_CNF-satisfiability test by counting and polynomial average time._] SIAM Journal on Computing 18(2), 1989, pp. 385–391. \
\[4\] O. Kullmann. _The combinatorics of conflicts between clauses._ SAT 2003, Lecture Notes in Computer Science 2919, Springer, 2004, pp. 426–440. \
\[5\] T. Peitl and S. Szeider. #link("https://arxiv.org/abs/2206.15225")[_Are hitting formulas hard for resolution?_] Discrete Applied Mathematics, 2023; arXiv:2206.15225. \
\[6\] A. Ambainis, M. Kokainis and R. Kothari. #link("https://doi.org/10.4230/LIPIcs.CCC.2016.4")[_Nearly optimal separations between communication (or query) complexity and partitions._] CCC 2016, LIPIcs 50, article 4. \
\[7\] R. Aharoni and N. Linial. _Minimal non-two-colorable hypergraphs and minimal unsatisfiable formulas._ Journal of Combinatorial Theory, Series A 43(2), 1986, pp. 196–204. \
\[8\] S. Jukna, A. Razborov, P. Savický and I. Wegener. _On P versus NP $inter$ co-NP for decision trees and read-once branching programs._ Computational Complexity 8, 1999, pp. 357–370. \
\[9\] P. Savický. #link("https://eccc.weizmann.ac.il/report/2002/009/")[_On determinism versus unambiguous nondeterminism for decision trees._] ECCC TR02-009, 2002. \
\[10\] R. Kothari, D. Racicot-Desloges and M. Santha. #link("https://arxiv.org/abs/1504.01339")[_Separating decision tree complexity from subcube partition complexity._] APPROX-RANDOM 2015; arXiv:1504.01339. \
\[11\] M. Göös, T. Pitassi and T. Watson. _Deterministic communication vs. partition number._ FOCS 2015; SIAM Journal on Computing 47(6), 2018. \
\[12\] K. Balodis, S. Ben-David, M. Göös, S. Jain and R. Kothari. #link("https://arxiv.org/abs/2102.08348")[_Unambiguous DNFs and Alon–Saks–Seymour._] FOCS 2021; arXiv:2102.08348. \
\[13\] A. V. Aho, J. D. Ullman and M. Yannakakis. _On notions of information transfer in VLSI circuits._ STOC 1983, pp. 133–139. \
\[14\] E. Ben-Sasson, R. Impagliazzo and A. Wigderson. #link("https://doi.org/10.1007/s00493-004-0036-5")[_Near optimal separation of tree-like and general resolution._] Combinatorica 24(4), 2004, pp. 585–603. \
\[15\] G. Braulov, Y. Filmus and A. V. Smal. #link("https://arxiv.org/abs/2612.37676v1")[_Hitting is Nullstellensatz in disguise._] arXiv:2612.37676v1, 2026.
