#let author = "Daniel Berlin"
#let title = "A (5/2 - o(1))n Full-Basis Circuit Lower Bound for Binary-Encoded 3-SAT"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.86in, y: 0.68in), numbering: "1")
#set text(size: 10.0pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let FF = $bb(F)$
#let ZZ = $bb(Z)$
#let sfNP = $sans("NP")$
#let SAT3 = $upright("3-SAT")$
#let degF2 = $deg_(FF_2)$
#let Sconst = $S_(upright("const"))$
#let Swire = $S_(upright("wire"))$
#let Pr = $op("Pr")$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    A $(5/2 - o(1))n$ Full-Basis Circuit Lower Bound \
    for Binary-Encoded $SAT3$
  ]

  #v(0.35em)
  #author#footnote[The circuit lower bound is formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/threesat-circuit-lb")[github.com/dberlin/random-agent-research/tree/main/threesat-circuit-lb].] \
  27 December 2026
]

#v(0.45em)

*Abstract.* We prove that every acyclic Boolean circuit over the full binary basis $B_2$ deciding the natural binary encoding of $SAT3$ on $n$ input bits has size at least $(5/2 - o(1))n$. Specifically, in the standard model of Yianni and Allahyar (`arXiv:2611.30887`, 2026) where $m = 2^w - 1$ clauses over $m$ variables are encoded by $n = 3m(w+1)$ bits, we prove that for every $w >= 30$,
$ C_(B_2)(SAT3_n) >= 5/2 n - 12 m ceil(log_2 w) - 69 m = 5/2 n - (4 + o(1)) (n log_2 log_2 n) / (log_2 n). $
This strictly improves the previous best lower bound for binary-encoded $SAT3$ from $17/7 n - o(n) approx 2.42857 n$ to $5/2 n - o(n) = 2.5 n$ (a gain of $+1/14 n$) and reaches the natural ceiling of the full-degree plus weighted gate-elimination framework of Kojevnikov and Kulikov (2010, $7/3 n - c$). While stronger $B_2$-circuit lower bounds are known for explicit artificial functions in $sfNP$ (Blum 1984; Demenkov–Kulikov 2011; Find–Golovnev–Hirsch–Kulikov 2016; Li–Yang STOC 2022, up to $(3.1 - o(1))n$), $5/2 n - o(n)$ is the strongest known bound for binary-encoded $SAT3$. Our proof combines (i) Schnorr's degree bound $M(C) >= degF2 (F) - 1$ on nonlinear gates, (ii) a sharp weighted gate-elimination Step Lemma for $Phi(C) = 2 L(C) + M(C)$ achieving $Delta Phi >= 4$ per restricted variable via maximum-distance bottom gates in the ancestor cone of the topologically first fan-out-$>= 2$ gate, $4$-mixedness, and a DAG constant-cascade and escape-path analysis, and (iii) a sparse random full-degree, $4$-mixed gadget of density $1/(w - 1)$ embedded into $SAT3_n$ via a single fixed high bit ($b_(w-1) = 1$) and an ordered-witness separation argument.

= Introduction, circuit model, and main results

Proving non-trivial lower bounds on the size of general acyclic Boolean circuits over the full binary basis $B_2$ is a central challenge in circuit complexity. For explicit artificial functions in $sfNP$, the state of the art has progressed from Blum's $3n - o(n)$ bound \[1\] and Demenkov and Kulikov's $3n - o(n)$ bound via affine dispersers \[2\] to $(3 + 1/86)n - o(n)$ by Find, Golovnev, Hirsch, and Kulikov \[3\] and $(3.1 - o(1))n$ by Li and Yang \[4\]. For symmetric Boolean functions, Stockmeyer \[5\] established a $2.5 n - O(1)$ bound.

For *natural* $sfNP$-complete problems under their standard binary encodings, however, transferring disperser-based constructions is substantially more constrained. Recently, Yianni and Allahyar \[6\] established the first bound exceeding $7/3 n$ for binary-encoded $SAT3$, proving
$ C_(B_2)(SAT3_n) >= 17/7 n - O((n log log n) / (log n)) approx 2.42857 n - o(n) $
by combining Schnorr's nonlinear-gate degree bound \[7\] with a weighted gate-elimination analysis inspired by Kojevnikov and Kulikov \[8\] (who achieved $7/3 n - c$ for full-degree functions with a $3$-mixedness-type property). The bottleneck in \[6\] arises in a $2$-variable elimination configuration where only $7$ unit-weight nonlinear gates are eliminated, yielding an average drop of $Delta Phi = 7/2$ per variable instead of $4$.

In this paper, we eliminate that bottleneck completely, proving a sharp $Delta Phi >= 4$ per restricted variable for $Phi(C) = 2 L(C) + M(C)$ under block-freezable $4$-mixedness and constructing a sparse-gadget $SAT3_n$ embedding that satisfies all required hypotheses. This improves the leading constant for binary-encoded $SAT3$ from $17/7$ to $5/2$ and matches the natural barrier of the full-degree plus weighted gate-elimination method.

== Exact $B_2$-circuit model and reduced-DAG conventions

A *circuit* $C$ over the full binary basis $B_2$ on an input variable set $V$ is a finite directed acyclic graph (DAG) whose source nodes are labeled by variables in $V$ (with unlimited fan-out) and whose internal nodes (*gates*) each have in-degree $2$ and compute one of the $10$ non-degenerate binary Boolean functions:
- *$2$ linear gates* in ${xor, equiv}$, each assigned *weight $2$*;
- *$8$ nonlinear ($U_2$-) gates* of the form $g(a, b) = ((a xor c_1) and (b xor c_2)) xor c_3$ for $c_1, c_2, c_3 in {0, 1}$, each assigned *weight $1$*.

Each gate may have arbitrary fan-out (out-degree). One node (either a gate, an input variable, or a constant $0, 1$ when $C$ has $0$ gates) is designated as the *output* of $C$, together with an *output negation bit* $sigma_(upright("out")) in {0, 1}$. Note that negations on any internal wire or on the circuit output are absorbed *for free* into the $10$ non-degenerate binary gate types (or into $sigma_(upright("out"))$ if $C$ has $0$ gates): negating any input or output of a linear gate yields a linear gate, and negating any input or output of a nonlinear $U_2$-gate yields a nonlinear $U_2$-gate.

Let $L(C)$ denote the number of linear gates in $C$, $M(C)$ the number of nonlinear gates in $C$, $|C| = L(C) + M(C)$ the total number of gates, and define the *weight functional*
$ Phi(C) := 2 L(C) + M(C). $
A circuit $C$ computing a Boolean function $F$ on active variables $V$ is *$Phi$-minimal* if $Phi(C)$ is minimum among all #box[$B_2$-circuits] computing $F$. Every $Phi$-minimal circuit automatically satisfies the following *reduced-DAG conventions*:
1. *No constant or wire gates:* every gate computes a non-constant, non-wire function of its two inputs.
2. *No parallel inputs:* no gate takes the same node $u$ as both inputs (a gate $g(u, u)$ computes a constant or wire and can be removed, strictly decreasing $Phi$).
3. *No dangling (dead) nodes:* every non-output gate has out-degree $deg(g) >= 1$, and if every variable in $V$ is essential for $F$, then every $x in V$ has out-degree $deg(x) >= 1$.

Notice that wire-negation absorption preserves $L(C)$, $M(C)$, $|C|$, and $Phi(C)$. Note also that \[6, Definition 2.2\] permits arbitrary gates of arity $<= 2$ (including unary gates, constants, and repeated inputs); all such degenerate gates simplify for free (via constant propagation, wire-negation absorption, and parallel-input elimination) into our reduced-DAG model without increasing $L(C)$, $M(C)$, $|C|$, or $Phi(C)$. When we restrict an input variable $x in V$ to a constant $c in {0, 1}$, every gate receiving $x$ becomes either a constant or a wire (possibly negated), which is eliminated in topological order by propagating constants and absorbing wire negations into child gates (or into $sigma_(upright("out"))$ if the output gate becomes a wire), then eliminating any resulting parallel-input gates $g(u, u)$ and dead nodes. This simplification never creates new gates and never increases $L$, $M$, or $Phi$.

== Binary-encoded $SAT3$ and main theorems

Following Yianni and Allahyar \[6, Definition 2.1\], for each integer $w >= 5$, let $m := 2^w - 1$ and $n := 3m(w + 1)$. An input $X in {0, 1}^n$ encodes a $3$-CNF formula with $m$ clauses over $m$ Boolean variables ${1, dots, 2^w - 1}$: each of the $3m$ literals is encoded by $w + 1$ bits, consisting of a $w$-bit little-endian binary variable identifier $(b_0, dots, b_(w-1)) in {0, 1}^w$ representing $sum_(i=0)^(w-1) b_i 2^i$ and a $1$-bit sign ($0$ for positive, $1$ for negative). The all-zero identifier $0^w$ is classified as *invalid* (if any literal has identifier $0^w$, the formula is rejected). The Boolean function $SAT3_n : {0, 1}^n -> {0, 1}$ outputs $1$ if and only if all $3m$ literal identifiers are valid (in ${1, dots, 2^w - 1}$) and the resulting $3$-CNF formula is satisfiable.

*Definition 1 ($r$-Mixedness).* _A Boolean function $F : {0, 1}^N -> {0, 1}$ is *$r$-mixed* on a set $V$ of active variables if $|V| >= r$ and for every $r$-subset $S subset.eq V$, all $2^r$ subfunctions obtained from $F$ by fixing the variables in $S$ to constants in ${0, 1}$ are pairwise distinct._

*Theorem 1 (Weighted Gate Elimination + Full-Degree Lower Bound).* _Let $F : {0, 1}^N -> {0, 1}$ be a Boolean function over $N = B dot w'$ variables partitioned into $B$ disjoint blocks of $w'$ variables, and let $k in {1, dots, w' - 5}$. Suppose:_
1. _(Full algebraic degree) $degF2 (F) = N$._
2. _(Block-freezable $4$-mixedness) There is a freezing rule that, whenever any active block drops to $<= k + 4$ unset variables, fixes its remaining unset variables to constants so that as long as at least one active block remains (each having $>= k + 5$ unset variables), the restricted function is non-constant, depends essentially on every remaining active variable, and is $4$-mixed on the set of all remaining active variables._

_Then every $B_2$-circuit $C$ computing $F$ satisfies_
$ 2 L(C) + M(C) >= 4(N - B(k + 4)) quad upright("and") quad M(C) >= N - 1, $
_and consequently_
$ |C| = L(C) + M(C) >= 5/2 N - 2 B(k + 4) - 1/2. $

*Theorem 2 (Improved Circuit Lower Bound for Binary-Encoded $SAT3$).* _For every integer $w >= 30$, let $m = 2^w - 1$ and $n = 3m(w + 1)$. Then every acyclic $B_2$-circuit $C$ computing $SAT3_n$ satisfies_
$ |C| >= 5/2 n - 12 m ceil(log_2 w) - 69 m = 5/2 n - (4 + o(1)) (n log_2 log_2 n) / (log_2 n). $

*Remark 1 (Natural ceiling of the method).* _Since $|C| = L(C) + M(C) = 1/2 Phi(C) + 1/2 M(C)$, pairing $Delta Phi >= 4$ per variable with Schnorr's bound $M(C) >= N - 1$ yields exactly $1/2 (4N) + 1/2 (N - 1) = 5/2 N - 1/2$. Surpassing $5/2 N$ within this framework would require either $Delta Phi > 4$ per variable (blocked already by a binary tree of nonlinear gates or a chain of linear gates, where restricting one variable eliminates at most $4$ in $Phi$) or a nonlinear-gate lower bound $M(C) > N$, which remains open for explicit functions._

= Schnorr's degree bound on nonlinear gates

For completeness, we include the short proof of Schnorr's multiplicative complexity bound \[7\].

*Lemma 1 (Schnorr's Degree Lemma).* _For every $B_2$-circuit $C$ computing $F : {0, 1}^N -> {0, 1}$, we have $M(C) >= degF2 (F) - 1$._

*Proof.* We induct on $M(C)$. If $M(C) = 0$, then $C$ contains only linear gates, so $F$ is affine over $FF_2$ and $degF2 (F) <= 1 = M(C) + 1$.

Now suppose $M(C) >= 1$, and let $g_1 = ((u_1 xor c_1) and (v_1 xor c_2)) xor c_3$ be a topologically first nonlinear gate in $C$. Its inputs $u_1, v_1$ are computed solely by linear gates, hence are affine functions of $x_1, dots, x_N$ over $FF_2$. If $u_1$ is constant, then $g_1$ is affine and can be replaced by a linear subcircuit (reducing $M(C)$ by $1$), whence $degF2 (F) <= M(C) < M(C) + 1$ by induction.

Otherwise, $u_1(x)$ depends on some variable $x_i$; write $u_1(x) = x_i xor ell(x_(-i))$ where $ell$ is affine and independent of $x_i$. Substituting $x_i = ell(x_(-i)) xor c_1$ sets $u_1 xor c_1 = 0$, so $g_1 = c_3$ becomes constant and is eliminated, yielding a function $F_0 (x_(-i))$ computable with at most $M(C) - 1$ nonlinear gates. Substituting $x_i = ell(x_(-i)) xor c_1 xor 1$ sets $u_1 xor c_1 = 1$, so $g_1 = v_1 xor c_2 xor c_3$ becomes affine and is eliminated, yielding a function $F_1 (x_(-i))$ computable with at most $M(C) - 1$ nonlinear gates. By the induction hypothesis, $degF2 (F_0), degF2 (F_1) <= M(C)$. Since
$ F(x) = F_0 (x_(-i)) xor (u_1 (x) xor c_1) (F_0 (x_(-i)) xor F_1 (x_(-i))) $
and $degF2 (u_1 xor c_1) = 1$, we obtain $degF2 (F) <= M(C) + 1$. #h(1fr) $square$

= The weighted gate-elimination Step Lemma and Theorem 1

The core technical ingredient of Theorem 1 is the following Step Lemma achieving an amortized drop of $Delta Phi >= 4$ per restricted variable.

*Lemma 2 (Step Lemma).* _Let $F$ be a non-constant Boolean function on a set $V$ of active variables with $|V| >= 4$ such that every $x in V$ is essential and $F$ is $4$-mixed on $V$. Let $C$ be a $Phi$-minimal $B_2$-circuit computing $F$. Then there exists either:_
- _one variable $x in V$ and $c in {0, 1}$ such that the restricted function $F|_(x = c)$ admits a $B_2$-circuit $C'$ (obtained from $C|_(x = c)$ by constant/wire simplification and, in Subcase 5a, a local same-weight rewiring) with $Phi(C') <= Phi(C) - 4$, or_
- _two distinct variables $x, y in V$ and $c_1, c_2 in {0, 1}$ such that the restricted function $F|_(x = c_1, y = c_2)$ admits a $B_2$-circuit $C'$ with $Phi(C') <= Phi(C) - 8$._

*Proof.* We first record three immediate structural consequences of $Phi$-minimality of $C$:
- *(M1)* Every gate $g$ computes a non-constant, non-wire function of two distinct inputs and has out-degree $deg(g) >= 1$ (except the unique output gate). Every active variable $x in V$ has $deg(x) >= 1$.
- *(M2)* No *non-output* gate $g_1 (x, u)$ feeds *only* into gates that also take $x$ as their other input. Indeed, suppose every child $g_i$ of $g_1$ has inputs $(x, g_1(x, u))$. For any child $g_i$: if $g_i$ is nonlinear (weight $1$), then whether $g_1$ is linear or nonlinear, the composite binary function $(x, u) |-> g_i (x, g_1 (x, u))$ becomes constant whenever $x$ takes $g_i$'s controlling value, so the two truth-table entries of $g_i (x, g_1 (x, u))$ in the row where $x$ takes $g_i$'s controlling value are equal, which excludes $xor$ and $equiv$; hence its $Phi$-cost is at most $1 = w(g_i)$ (independently verified over all $10 times 10$ gate pairs). If $g_i$ is linear (weight $2$), every binary function of $(x, u)$ has $Phi$-cost at most $2 = w(g_i)$. Replacing each child $g_i$ by a single gate (or wire/constant) of $(x, u)$ does not increase $sum w(g_i)$ and renders the non-output gate $g_1$ dead, strictly decreasing $Phi(C)$ by at least $w(g_1) >= 1$.
- *(M3)* If $g_1 (x, u)$ and $g_2 (x, v)$ are nonlinear gates with *opposite* controlling values for $x$ (say $x = 0$ makes $g_1$ constant and $x = 1$ makes $g_2$ constant), then $g_1$ cannot be an input to $g_2$ (and $g_2$ cannot be an input to $g_1$): if $v = g_1$, then $g_2 (x, g_1 (x, u))$ is constant at $x = 1$ (controlling for $g_2$) and constant at $x = 0$ (since $g_1$ is constant), hence independent of $u$, contradicting (M1).

Note also that since $F$ is $4$-mixed on $V$ ($|V| >= 4$), restricting any $1$ or $2$ variables in $V$ leaves a non-constant function, so no gate that becomes constant under a $1$- or $2$-variable restriction can be the output gate. We now perform an exhaustive case analysis.

*Case 1: Some $x in V$ has $deg(x) >= 3$.*
- If $x$ feeds into $>= 2$ linear gates: set $x = 0$. At least $2$ linear gates and $1$ other gate are eliminated, giving $Delta Phi >= 2 + 2 + 1 = 5 >= 4$.
- If $x$ feeds into $1$ linear gate and $>= 2$ nonlinear gates: pick one nonlinear child $g_1$ of $x$ and set $x = c$ to its controlling value. Then $g_1$ becomes constant (hence is not the output gate), and by (M2) $g_1$ feeds into at least one gate $g_4$ not fed by $x$. Eliminating the children of $x$ and $g_4$ gives $Delta Phi >= 2 + 1 + 1 + 1 = 5 >= 4$.
- If $x$ feeds into $>= 3$ nonlinear gates (and $0$ linear gates): set $x = c$ to the controlling value of one nonlinear child $g_1$. Again $g_1$ is not the output gate and by (M2) feeds into a gate $g_4$ not fed by $x$, eliminating $>= 4$ gates ($Delta Phi >= 4$).

*Case 2: Some $x in V$ has $deg(x) = 2$, feeding into two linear gates.*
Set $x = 0$: both linear gates become wires and are eliminated, giving $Delta Phi >= 2 + 2 = 4$.

*Case 3: Some $x in V$ has $deg(x) = 2$, feeding into one linear gate $g_1$ and one nonlinear gate $g_2$.*
Set $x = c$ to the controlling value of $g_2$. Then $g_2$ becomes constant (not the output gate), and by (M2) $g_2$ feeds into a gate $g_3 != g_1$. Eliminating $g_1, g_2, g_3$ gives $Delta Phi >= 2 + 1 + 1 = 4$.

*Case 4: Some $x in V$ has $deg(x) = 2$, feeding into two nonlinear gates $g_1, g_2$.*
- *Subcase 4a ($g_1, g_2$ have the same controlling value $c$ for $x$):* Set $x = c$. Both $g_1, g_2$ become constants (neither is the output gate). If $g_1$ and $g_2$ together have $>= 2$ distinct children outside ${g_1, g_2}$, then $>= 4$ gates are eliminated ($Delta Phi >= 4$). Otherwise, since by (M2) neither $g_1$ nor $g_2$ can feed only into the other, they share a single unique child $g_3 in.not {g_1, g_2}$ whose two inputs are $g_1$ and $g_2$. Then $g_3$ also becomes constant (not the output gate) and eliminates its child $g_4$, removing the $4$ distinct gates $g_1, g_2, g_3, g_4$ ($Delta Phi >= 4$).
- *Subcase 4b ($g_1, g_2$ have opposite controlling values for $x$, say $x = 0$ kills $g_1$ and $x = 1$ kills $g_2$):* By (M3), $g_1$ does not feed into $g_2$ and $g_2$ does not feed into $g_1$.
  - If $deg(g_1) >= 2$ (resp. $deg(g_2) >= 2$): set $x = 0$ (resp. $x = 1$), eliminating $g_1, g_2$ and $>= 2$ children ($Delta Phi >= 4$).
  - If $deg(g_1) = 1$ and its child $g_3$ is linear (resp. $g_2$ and $g_4$): set $x = 0$ (resp. $x = 1$), giving $Delta Phi >= 1 + 1 + 2 = 4$.
  - If $deg(g_1) = 1$ and $g_1$'s killed constant is *controlling* for its nonlinear child $g_3$ (resp. $g_2, g_4$): set $x = 0$. Then $g_3$ becomes constant (not the output gate). If $g_3$ feeds into some gate $g_5 != g_2$, then $g_1, g_2, g_3, g_5$ are eliminated ($Delta Phi >= 4$). If $g_3$ feeds only into $g_2$, then $g_2$ receives both $x = 0$ and the constant $g_3$, so $g_2$ becomes constant (not the output gate) and eliminates its child $g_4$, removing the $4$ distinct gates $g_1, g_2, g_3, g_4$ ($Delta Phi >= 4$).

*Case 5 (All remaining circuits): None of Cases 1–4 apply.*
Then every $x in V$ has $deg(x) in {1, 2}$, and every $x in V$ with $deg(x) = 2$ feeds into two nonlinear gates $g_1, g_2$ with opposite controlling values for $x$, each having $deg(g_1) = deg(g_2) = 1$ and feeding into nonlinear gates $g_3, g_4$ for which the killed constants of $g_1, g_2$ are *non-controlling*.

Let $h$ be a *topologically first* gate in $C$ with $deg(h) >= 2$ (or let $h$ be the output gate if every gate in $C$ has out-degree $<= 1$). Then every proper ancestor gate $g$ of $h$ in the DAG satisfies $deg(g) = 1$, so the proper ancestor cone of $h$ is a rooted tree of gates directed toward $h$.

We claim that $h$ cannot have both inputs in $V$. First, if every gate in $C$ has out-degree $<= 1$ so that $h$ is the output gate, then having both inputs of $h$ in $V$ implies $F = h(x, y)$ depends on at most $2$ variables, contradicting $4$-mixedness ($|V| >= 4$). Otherwise $deg(h) >= 2$: if $h$ were linear, both inputs would have $deg = 1$ (since all $deg = 2$ variables feed only into nonlinear gates), so $F$ would depend on those two variables only through their parity, contradicting $2$-mixedness; if $h$ were nonlinear, neither input can have $deg = 1$ (fixing the other input to its controlling value would make $F$ independent of the $deg = 1$ input, contradicting $2$-mixedness), so both inputs have $deg = 2$, which in Case 5 forces $deg(h) = 1$, contradicting $deg(h) >= 2$.

Hence the proper ancestor cone of $h$ is nonempty. Choose a proper ancestor gate *$g_1$ of $h$ at maximum directed distance from $h$* in the tree of proper ancestors. By maximality of distance, both inputs of $g_1$ are distinct active variables $x, y in V$ (i.e., $g_1$ is a bottom gate). By the same $2$-mixedness argument as above, $g_1$ is a nonlinear gate and $deg(x) = deg(y) = 2$. Relabeling the polarities of $x, y$ if needed (which preserves $4$-mixedness and $Phi$) and absorbing wire negations into adjacent gates without loss of generality, write:
- $g_1 = x and y$ (killed to $0$ by $x = 0$ or $y = 0$), with $deg(g_1) = 1$, feeding into its unique child $g_3 = g_1 or w$ (where $g_1 = 0$ is non-controlling for $g_3$; note $g_3$ is in the ancestor cone of $h$, possibly $g_3 = h$),
- $g_2 = not x and u$ (killed to $0$ by $x = 1$), with $deg(g_2) = 1$, feeding into $g_4$ (where $g_2 = 0$ is non-controlling for $g_4$),
- $g'_2 = not y and v$ (killed to $0$ by $y = 1$), with $deg(g'_2) = 1$, feeding into $g'_4$ (where $g'_2 = 0$ is non-controlling for $g'_4$).

First, *$g_2 != g'_2$*: otherwise $x$ and $y$ enter $C$ solely through $g_1 = x and y$ and $g_2 = not x and not y$, which evaluate identically to $(0, 0)$ at $(x, y) = (0, 1)$ and $(1, 0)$, forcing $F|_(0, 1) = F|_(1, 0)$ and contradicting $2$-mixedness.

Now consider the sibling $w$ of $g_1$ in $g_3 = g_1 or w$. Since $g_1$ is at maximum directed distance from $h$, $w$ cannot have any gate as an input (else that gate would lie at strictly greater distance from $h$). Thus $w$ is either an active variable or a bottom gate.

- *Subcase 5a: $g_3 = g_4$ (or symmetrically $g_3 = g'_4$).*
  Then $w = g_2 = not x and u$, so $g_3 = (x and y) or (not x and u)$ (up to wire polarities, where $g_1, g_2$ have opposite controlling values for $x$ and their killed constants are non-controlling for $g_3$). Set $y = 1$ ($1$ variable):
  - $g_1$ becomes the wire $x$ (eliminated, $+1$).
  - $g_3$ becomes $x or (not x and u) = x or u$. More generally, across all $2^6 = 64$ polarity combinations where $g_1, g_2$ have opposite controlling values for $x$ and their killed constants are non-controlling for $g_3$, fixing $y$ to its non-controlling value for $g_1$ turns $g_3$ into a single $U_2$-gate of $(x, u)$ of weight $1$ (never a linear gate, as verified exhaustively). Since $deg(g_2) = 1$, $g_2$ becomes dead and is eliminated ($+1$).
  - $g'_2$ becomes constant $0$ (eliminated, $+1$), and its child $g'_4$ is eliminated ($+1$).
  If $g'_4 != g_2$, then $g_1, g_2, g'_2, g'_4$ are $4$ distinct eliminated gates ($Delta Phi >= 4$). If $g'_4 = g_2$, then because the wire from $g'_2$ into $g_2$ may be negated, fixing $y = 1$ sets $g'_2 = 0$ and hence sets $u$ to a constant $b in {0, 1}$ (indeed, the non-controlling condition for $g'_2 -> g_2$ forces $b = 1$). In either case ($b = 0$ or $b = 1$), $g_2 = not x and b$ becomes a constant or wire, and $g_3 = x or (not x and b)$ becomes a wire ($x$, for $b = 0$) or constant ($1$, for $b = 1$) and is eliminated as well, removing the $4$ distinct gates $g_1, g'_2, g_2, g_3$ ($Delta Phi >= 4$).

- *Subcase 5b: $g_3 != g_4$, $g_3 != g'_4$, and $w = z in V$ is an active variable.*
  We first verify $z in.not {x, y}$: in Case 5, $deg(x) = 2$ with children ${g_1, g_2}$, and by (M3) $g_1$ does not feed into $g_2$. Since $g_1$ feeds into $g_3$, we have $g_3 != g_2$, so $x$ cannot be an input to $g_3$ (and symmetrically $y$ cannot be an input to $g_3$). Next, by $3$-mixedness, $deg(z) = 2$ (if $deg(z) = 1$, setting $x = 1, y = 1$ makes $g_3 = 1$ and makes $F$ independent of $z$, giving $F|_(1, 1, 0) = F|_(1, 1, 1)$). Thus $z$ feeds into $g_3$ (killed by $z = 1$) and a second nonlinear gate $g''_2$ (killed by $z = 0$). By (M3), $g_3$ does not feed into $g''_2$. Set $z = 1$ ($1$ variable):
  - $g_3$ becomes constant $1$ (not the output gate), eliminating $g_3$ ($+1$) and at least one child $g_5 != g''_2$ of $g_3$ ($+1$).
  - Since $deg(g_1) = 1$ and $g_1$ feeds only into $g_3$, $g_1$ becomes dead and is eliminated ($+1$).
  - $g''_2$ becomes a wire and is eliminated ($+1$).
  All four gates $g_1, g_3, g_5, g''_2$ are distinct, so $Delta Phi >= 4$.

- *Subcase 5c: $g_3 != g_4$, $g_3 != g'_4$, and $w$ is a bottom gate.*
  Write $w = z_1 and z_2$ (up to negations; $w$ is a nonlinear gate with $deg(w) = 1 -> g_3$ and $deg(z_1) = deg(z_2) = 2$). Since $w in.not {g_1, g_2, g'_2}$ and $deg(x) = deg(y) = 2$, we have ${z_1, z_2} inter {x, y} = emptyset$, so $x, y, z_1, z_2$ are $4$ distinct active variables.

  First, we prove *$g_4 != g'_2$* (and symmetrically $g'_4 != g_2$): if $g_4 = g'_2$, then $g_2$ feeds only into $g'_2$. Fixing $(z_1, z_2)$ to make $w = 1$ (controlling for $g_3$) kills $g_3$ and hence disconnects $g_1 = x and y$; simultaneously fixing $y = 1$ (controlling for $g'_2$) kills $g'_2$ and hence disconnects $g_2$. Since $x$ feeds only into $g_1$ and $g_2$, the restricted function becomes independent of $x$ after fixing $3$ variables $(z_1, z_2, y)$, contradicting $4$-mixedness.

  Now set *$x = 1, y = 1$ ($2$ variables)*. Define two subsets of gates of $C$:
  - Let $Sconst$ be the set of all gates in $C$ that become constants under $(x, y) = (1, 1)$ (propagated iteratively in topological order). Under $(x, y) = (1, 1)$, we have $g_1 = 1$, $g_3 = 1$, $g_2 = 0$, $g'_2 = 0$, so ${g_1, g_3, g_2, g'_2} subset.eq Sconst$ are $4$ distinct gates. Set $T := Sconst without {g_1}$ and $t := |T| >= 3$.
  - Let $Swire$ be the set of all gates in $C without Sconst$ having at least one input in $Sconst$, and set $s_w := |Swire|$.

  We first verify the exact before/after gate count. Because all children of $x$ and $y$ lie in ${g_1, g_2, g'_2} subset.eq Sconst$, no gate outside $Sconst$ takes $x$ or $y$ as an input. Every gate $r in Swire$ has *at most one* input in $Sconst$ (if both inputs lay in $Sconst$, then $r$ would become constant and belong to $Sconst$); hence $r$ has exactly one input in $Sconst$ and one non-constant input outside $Sconst union {x, y}$, so $r$ becomes a wire (possibly negated). Moreover, since $deg(g_1) = 1$ with unique child $g_3 in T$, every edge from $Sconst$ to $Swire$ originates in $T$. Finally, $w = z_1 and z_2$ has both inputs in $V without {x, y}$, so $w in.not Sconst union Swire$, and since $deg(w) = 1$ with unique child $g_3 in Sconst$, $w$ is not the output gate and becomes dead once $Sconst$ is removed.

  Therefore, the four sets ${g_1}$, $T = Sconst without {g_1}$, $Swire$, and ${w}$ are *pairwise disjoint* subsets of the gates of $C$. To form the simplified circuit $C'$ for $F|_(x=1, y=1)$: (i) replace every gate in ${g_1} union T$ by its constant value and delete it; (ii) delete the now-dead gate $w$; (iii) process $Swire$ in topological order, replacing each $r in Swire$ by its non-constant input wire and absorbing any negation for free into its children (or into $sigma_(upright("out"))$ if $r$ is the output gate) and deleting $r$; (iv) eliminate any resulting parallel-input gates or dead nodes. Because *no new gates are created* and wire-negation absorption preserves the linear/nonlinear type of every surviving gate, we obtain
  $ |C'| <= |C| - (1 + t + s_w + 1) = |C| - (t + s_w + 2) quad upright("and") quad Phi(C') <= Phi(C) - (t + s_w + 2). $

  It remains to prove $t + s_w >= 6$ (which gives $Phi(C') <= Phi(C) - 8$):
  1. Because $F|_(x=1, y=1)$ is non-constant, no gate in $T$ is the output gate. Thus every gate in $T$ has out-degree $>= 1$, and all outgoing edges from $T$ enter $T union Swire$. Since $T$ is a finite acyclic DAG, at least one edge leaves $T$ into $Swire$, so $s_w >= 1$.
  2. As shown above, every gate in $Swire$ receives at most $1$ incoming edge from $T$.
  3. *Escape-path invariant:* There exists a directed path in $T union Swire$ from $g_3$ to $Swire$ that avoids ${g_2, g'_2}$. Otherwise, every directed path from $g_1$ to the output gate passes through ${g_2, g'_2}$. Replacing $g_1$ by the constant $0$ would then leave the function computed by $C$ unchanged on all inputs: whenever $(x, y) != (1, 1)$ we already have $g_1 = 0$, while for $(x, y) = (1, 1)$ both $g_2 = 0$ and $g'_2 = 0$ block every path from $g_3$ to the output. Deleting $g_1$ would strictly decrease $Phi(C)$, contradicting $Phi$-minimality.
  4. Suppose for contradiction that $t + s_w <= 5$. Since $t >= 3$ and $s_w >= 1$, we have $(t, s_w) in {(3, 1), (3, 2), (4, 1)}$.
     - *If $t = 3$ ($T = {g_3, g_2, g'_2}$):* We have $g_2 arrow.r.not g'_2$, $g'_2 arrow.r.not g_2$ (shown above), and $g_3$ has in-degree $0$ from $T$ (its inputs are $g_1, w in.not T$). Hence both $g_2$ and $g'_2$ must send their outgoing edges to $Swire$, and by (3) $g_3$ must also send an edge directly to $Swire$. This gives $>= 3$ edges from $T$ to $Swire$, forcing $s_w >= 3$ by (2), a contradiction.
     - *If $t = 4, s_w = 1$ ($T = {g_3, g_2, g'_2, q}$, $Swire = {r}$):* By (2), at most $1$ edge leaves $T$ (to $r$), which must leave from a unique sink of $T$. If $g_2$ or $g'_2$ were the unique sink of $T$, every path from $g_3$ to $r$ would pass through ${g_2, g'_2}$, contradicting (3). Since $g_3$ has in-degree $0$ from $T$, $g_3$ cannot be the unique sink of $T$. Hence $q$ is the unique sink of $T$ ($q -> r$). Since $g_2$ and $g'_2$ have no edges to ${g_3, g_2, g'_2, r}$, both must feed into $q$ ($g_2 -> q$ and $g'_2 -> q$), saturating $q$'s in-degree $2$. Thus $g_3$ cannot feed into $q$ or $r$, so every outgoing edge of $g_3$ enters ${g_2, g'_2}$, contradicting (3).

  Therefore $t + s_w >= 6$, yielding $Phi(C') <= Phi(C) - 8$ after restricting $2$ variables. #h(1fr) $square$

*Proof of Theorem 1.* Let $C_0$ be any $B_2$-circuit computing $F$. Replace $C_0$ by a $Phi$-minimal circuit $C$ for $F$ ($Phi(C) <= Phi(C_0)$). Repeat the following loop while at least one active block remains:
1. Apply Lemma 2 to $C$, restricting $r in {1, 2}$ active variables and obtaining a $B_2$-circuit $C'$ for the restricted function with $Phi(C') <= Phi(C) - 4 r$; replace $C'$ by a $Phi$-minimal circuit for the restricted function.
2. While any active block has $<= k + 4$ remaining unset variables, apply the freezing rule to fix its remaining ($<= k + 4$) variables to constants (which never increases $Phi$) and replace by a $Phi$-minimal circuit.

Note that if a $2$-variable step drops a block from $k + 5$ to $k + 3$, it is immediately frozen in Step 2 (and if two blocks drop simultaneously, they are frozen sequentially). Each of the $B$ blocks loses at most $k + 4$ variables to freezing (total frozen variables $Z <= B(k + 4)$), so the total number of variables restricted in Step 1 is $R = N - Z >= N - B(k + 4)$. Since $Phi >= 0$ at termination,
$ 2 L(C_0) + M(C_0) = Phi(C_0) >= Phi(C) >= 4 R >= 4(N - B(k + 4)). $
Adding $M(C_0) >= N - 1$ from Lemma 1 gives $2(L(C_0) + M(C_0)) >= 5 N - 4 B(k + 4) - 1$, i.e., $|C_0| >= 5/2 N - 2 B(k + 4) - 1/2$. #h(1fr) $square$

= Sparse-gadget embedding into binary-encoded $SAT3$

We now prove Theorem 2 by constructing a sparse-gadget restriction of $SAT3_n$ satisfying all hypotheses of Theorem 1, fixing only a single high bit $b_(w - 1) = 1$ per literal (following the helper-clause restriction framework of Yianni and Allahyar \[6, Lemma 3.1\]). Fix any integer $w >= 30$, let $m = 2^w - 1$ and $n = 3m(w + 1)$, and set
$ u := w - 1 >= 29, quad k := 2 ceil(log_2 u) + 4. $
Note that letting $c := ceil(log_2 u)$, for $u >= 29$ we have $c >= 5$: for $c = 5$ ($29 <= u <= 32$), $k + 5 = 2c + 9 = 19 <= 29 <= u$; and for $c >= 6$, $u >= 2^(c - 1) + 1 >= 2c + 9 = k + 5$ (by induction on $c >= 6$, since $2^5 + 1 = 33 >= 21$ and $2^c - 2^(c - 1) = 2^(c - 1) >= 2$). Hence $1 <= k <= u - 5$ holds for every $w >= 30$.

== Existence of a sparse full-degree, $4$-mixed, witness-rich gadget $h$

*Lemma 3.* _For every integer $w >= 30$ (with $m = 2^w - 1$, $u = w - 1$, and $k = 2 ceil(log_2 u) + 4$), there exists a Boolean function $h : {0, 1}^u -> {0, 1}$ satisfying:_
1. _(Odd Hamming weight) $sum_(z in {0, 1}^u) h(z) equiv 1 (mod 2)$, so $degF2 (h) = u$._
2. _($4$-Mixedness) For every $k$-subcube $S subset.eq {0, 1}^u$, the restriction $h|_S$ is $4$-mixed on the $k$ free coordinates of $S$._
3. _(One-sided $3$-coordinate $1$-witnesses) For every $k$-subcube $S subset.eq {0, 1}^u$, every $3$-subset $I$ of the $k$ free coordinates of $S$, and every single assignment $alpha in {0, 1}^3$, there exists $gamma' in {0, 1}^(k - 3)$ such that $h|_S (alpha, gamma') = 1$._
4. _(Simultaneous $3$-coordinate $0$-witnesses) For every $k$-subcube $S subset.eq {0, 1}^u$, every $3$-subset $I$ of the $k$ free coordinates of $S$, and every unordered pair of distinct assignments ${alpha, beta} subset.eq {0, 1}^3$, there exists $gamma in {0, 1}^(k - 3)$ such that $h|_S (alpha, gamma) = h|_S (beta, gamma) = 0$._
5. _(Sparsity) Letting $S_0 := {2^u + sum_(i = 0)^(u - 1) z_i 2^i : h(z) = 1}$, we have $3 u |S_0| <= 2 m$._

*Proof.* Set $p := 1 / u$. Sample $h(z) ~ upright("Ber")(p)$ independently for all $z in {0, 1}^u without {1^u}$, and set $h(1^u) := 1 xor xor.big_(z != 1^u) h(z)$. Then Property (1) holds deterministically.

Fix any $k$-subcube $S subset.eq {0, 1}^u$. Note that $2^(k - 4) = 2^(2 ceil(log_2 u)) >= u^2$ and $2^(k - 3) >= 2 u^2$.
- *Failure of (2):* For any $4$-subset $J$ of the $k$ free coordinates of $S$ and any unordered pair of distinct $4$-bit assignments ${alpha, beta} subset.eq {0, 1}^4$, the two resulting $(k - 4)$-subcubes are disjoint and contain $2^(k - 4)$ corresponding pairs of points, at most one of which contains $1^u$. Each of the remaining at least $2^(k - 4) - 1$ pairs consists of independent $upright("Ber")(p)$ bits and disagrees with probability $2 p (1 - p)$, so the two subfunctions agree with probability at most $(1 - 2 p (1 - p))^(2^(k - 4) - 1)$. Summing over all $binom(k, 4) binom(16, 2) = 120 binom(k, 4)$ choices gives failure probability at most $120 binom(k, 4) (1 - 2 p (1 - p))^(2^(k - 4) - 1)$.
- *Failure of (3):* For any $3$-subset $I$ of the $k$ free coordinates of $S$ and any single $alpha in {0, 1}^3$, at least $2^(k - 3) - 1$ completions $gamma' in {0, 1}^(k - 3)$ avoid $1^u$, so $h|_S (alpha, gamma') = 0$ for all of them with probability at most $(1 - p)^(2^(k - 3) - 1)$. Summing over all $8 binom(k, 3)$ choices gives failure probability at most $8 binom(k, 3) (1 - p)^(2^(k - 3) - 1)$.
- *Failure of (4):* For any $3$-subset $I$ of the $k$ free coordinates of $S$ and any unordered pair of distinct ${alpha, beta} subset.eq {0, 1}^3$, the $2^(k - 3)$ pairs ${(alpha, gamma), (beta, gamma)}$ in $S$ are pairwise disjoint, so at least $2^(k - 3) - 1$ avoid $1^u$. Each such pair fails to evaluate to $(0, 0)$ with probability $1 - (1 - p)^2 <= 2 p$, giving failure probability at most $28 binom(k, 3) (2 p)^(2^(k - 3) - 1)$.

Using $1 - x <= e^(-x)$ and $u >= 29$, we have:
- $2 p (1 - p)(2^(k - 4) - 1) >= (2 / u)(1 - 1 / u)(u^2 - 1) = 2(u - 1 - 1 / u + 1 / u^2) >= 2 u - 2.07$, so $(1 - 2 p (1 - p))^(2^(k - 4) - 1) <= e^(2.07) e^(-2 u) < 7.93 e^(-2 u)$;
- $p (2^(k - 3) - 1) >= (2 u^2 - 1) / u = 2 u - 1 / u >= 2 u - 0.04$, so $(1 - p)^(2^(k - 3) - 1) <= e^(0.04) e^(-2 u) < 1.05 e^(-2 u)$;
- $(2 p)^(2^(k - 3) - 1) <= (2 / u)^(2 u^2 - 1) <= e^(-2 u)$ (since $2 / u < e^(-2)$ and $2 u^2 - 1 > u$ for $u >= 29$).

By a union bound over all $binom(u, k) 2^(u - k) <= 3^u < e^(1.099 u)$ $k$-subcubes of ${0, 1}^u$, using $120 binom(k, 4) <= 5 k^4$, $8 binom(k, 3) <= 1.4 k^3$, $28 binom(k, 3) <= 5 k^3$, and $k <= u$,
$ Pr[upright("any of (2)–(4) fails")] <= 3^u dot (5 k^4 dot 7.93 + 1.4 k^3 dot 1.05 + 5 k^3) e^(-2 u) <= 45 u^4 e^(-0.901 u). $
At $u = 29$, $45 dot 29^4 < 3.2 times 10^7$ while $e^(0.901 dot 29) > 2.2 times 10^(11)$, so $45 u^4 e^(-0.901 u) < 1.5 times 10^(-4) < 0.001$; since the derivative of $0.901 u - ln(45 u^4)$ is $0.901 - 4 / u > 0.76 > 0$ for all $u >= 29$, the probability that any of (2)–(4) fails is strictly less than $0.001$ for every $w >= 30$ (the exact union bound is $approx 7.46 times 10^(-14)$ at $w = 30$, $approx 4.78 times 10^(-69)$ at $w = 40$, and $approx 4.19 times 10^(-95)$ at $w = 100$).

Finally, for Property (5), since $h(1^u) <= 1$ and $2^u = 2^(w - 1) = (m + 1) / 2$, we have $bb(E)[abs(S_0)] <= (2^u - 1) / u + 1 < 2^u / u + 1$. By Markov's inequality,
$ Pr[3 u |S_0| > 2 m] <= (3 u (2^u / u + 1)) / (2 m) = (3 (m + 1)) / (4 m) + (3 u) / (2 m) = 3/4 + (3 + 6 u) / (4 m) < 0.76 $
for all $w >= 30$ (as $m = 2^w - 1 >= 2^(30) - 1 > 10^9$). Therefore, the total failure probability for Properties (2)–(5) is strictly less than $0.001 + 0.76 = 0.761 < 1$, so a deterministic function $h$ satisfying Properties (1)–(5) exists. #h(1fr) $square$

== Single-high-bit embedding, ordered-witness separation, and proof of Theorem 2

*Proof of Theorem 2.* Let $h : {0, 1}^u -> {0, 1}$ be the function from Lemma 3. Define the injective map $iota : {0, 1}^u -> {1, dots, 2^w - 1}$ by placing $z = (z_0, dots, z_(u - 1))$ in the $u = w - 1$ low-order bits $(b_0, dots, b_(w - 2))$ and fixing the single highest-order bit $b_(w - 1) = 1$:
$ iota(z) := 2^u + sum_(i = 0)^(u - 1) z_i 2^i in {2^u, dots, 2^w - 1} subset.eq {1, dots, 2^w - 1}. $
Crucially, *the invalid identifier $0^w$ is never produced* by $iota$.

Let $S_0 := {iota(z) : h(z) = 1}$. By Properties (1) and (5) of Lemma 3, $1 <= |S_0|$ and $3 u |S_0| <= 2 m$. Following the helper-clause restriction of Yianni and Allahyar \[6, Lemma 3.1\], restrict the $n$-bit input of $SAT3_n$ as follows:
1. Use the first $|S_0|$ clauses to force every variable $v in S_0$ to False via unit clauses $(not v or not v or not v)$ (sign bits set to $1$, negative).
2. In each of the remaining $m' := m - |S_0|$ clauses, fix all $3$ sign bits to $0$ (positive) and fix the single highest-order bit $b_(w - 1) = 1$ of all $3$ variable identifiers.

This leaves $N := 3 m' u$ free input bits $z = (z_(j, r))_(1 <= j <= m',\, r in {1, 2, 3})$ partitioned into $B := 3 m'$ disjoint blocks of $w' = u$ variables. Every literal identifier is valid (never $0^w$). Since every variable $v in.not S_0$ appears only positively, the assignment setting $v = upright("False")$ for $v in S_0$ and $v = upright("True")$ for $v in.not S_0$ satisfies the formula if and only if no free clause has all $3$ literals in $S_0$. Thus $SAT3_n$ restricts *exactly* to
$ F(z) = and.big_(j = 1)^(m') not (h(z_(j, 1)) and h(z_(j, 2)) and h(z_(j, 3))). $

We verify the two hypotheses of Theorem 1 for $F$:
- *Full algebraic degree:* Over $FF_2$, $F(z) = product_(j = 1)^(m') (1 xor h(z_(j, 1)) h(z_(j, 2)) h(z_(j, 3)))$. Because the $3 m'$ variable blocks are disjoint and $degF2 (h) = u$, the unique highest-degree monomial of $F$ is the product of all $N$ variables, so $degF2 (F) = N$.
- *Block-freezable $4$-mixedness (via ordered witnesses):* Whenever an active block $B_(j, r)$ drops to $<= k + 4$ unset variables, it still has at least $k + 3 > k$ unset variables (since each Step Lemma call restricts at most $2$ variables). Pick any $k$-subcube $S subset.eq B_(j, r)$ of its remaining unset variables; by Properties (3) and (4) of Lemma 3, $h|_S$ takes both values $1$ and $0$. If clause $j$ has another active block, freeze $B_(j, r)$ to a point with $h(B_(j, r)) = 1$; if $B_(j, r)$ is the last active block of clause $j$, freeze it to a point with $h(B_(j, r)) = 0$. Under this invariant, every inactive clause evaluates identically to $1$, every active clause has $1, 2,$ or $3$ active blocks (with any frozen blocks fixed to $h = 1$), and every active block has $>= k + 5$ unset variables.

  To verify $4$-mixedness on the set $V$ of all remaining active variables (assuming at least one active block remains, so $|V| >= k + 5 >= 19 >= 4$): let $v_1, v_2, v_3, v_4 in V$ be any $4$ distinct active variables and let $a != b in {0, 1}^4$ be any two distinct assignments to them. Choose an index $p in {1, 2, 3, 4}$ with $a_p != b_p$, and let $B^*$ (in clause $j^*$) be the active block containing $v_p$. We construct a single assignment $rho$ to $V without {v_1, v_2, v_3, v_4}$ in three ordered steps so that $F(a, rho) != F(b, rho)$:
  1. *First, separate $a$ and $b$ on the block $B^*$:* Since $v_p in B^*$ and $a_p != b_p$, the restrictions of $a$ and $b$ to $B^* inter {v_1, v_2, v_3, v_4}$ are distinct. Choose a $k$-subcube $S^* subset.eq B^*$ containing $B^* inter {v_1, v_2, v_3, v_4}$ (fixing variables outside $S^*$ arbitrarily) and extend $B^* inter {v_1, v_2, v_3, v_4}$ to a $4$-subset $J$ of the free coordinates of $S^*$ (fixing any padded coordinates in $J$ to $0$). By Property (2) of Lemma 3 ($4$-mixedness of $h$ on $S^*$), there exists an assignment $rho|_(B^*)$ to the remaining unset variables of $B^*$ such that $h(a|_(B^*), rho|_(B^*)) != h(b|_(B^*), rho|_(B^*))$. Swapping the labels of $a$ and $b$ if necessary, assume without loss of generality that
     $ h(a|_(B^*), rho|_(B^*)) = 1 quad upright("and") quad h(b|_(B^*), rho|_(B^*)) = 0. $
     Notice that clause $j^*$ now already evaluates to $1$ on $(b, rho)$ regardless of how the other active blocks of clause $j^*$ are assigned.
  2. *Second, force all other active blocks $B' != B^*$ of clause $j^*$ to $1$ on $a$ (one-sided $1$-witness):* For each other active block $B' != B^*$ of clause $j^*$, at most $3$ of the variables ${v_q}_(q != p)$ lie in $B'$. Choose a $k$-subcube $S subset.eq B'$ containing $B' inter {v_q}_(q != p)$, extend $B' inter {v_q}_(q != p)$ to a $3$-subset $I$ of the free coordinates of $S$, and pad all coordinates in $I without {v_q}_(q != p)$ with $0$ to form the single prescribed triple $alpha in {0, 1}^3$ induced by $a$. By Property (3) of Lemma 3, there exists $gamma' in {0, 1}^(k - 3)$ with $h|_S (alpha, gamma') = 1$. Setting $rho|_(B')$ accordingly (with $0$ on all padding coordinates of $I$) forces $h(a|_(B'), rho|_(B')) = 1$. Thus clause $j^*$ evaluates to $0$ on $(a, rho)$ and to $1$ on $(b, rho)$.
  3. *Third, force every other active clause $j != j^*$ to $1$ on both $a$ and $b$ (simultaneous $0$-witness):* Pick one active block $B_j$ of clause $j$. Choose a $k$-subcube $S subset.eq B_j$ containing $B_j inter {v_q}_(q != p)$ (fixing variables outside $S$ arbitrarily) and extend $B_j inter {v_q}_(q != p)$ to a $3$-subset $I$ of the free coordinates of $S$. Pad every coordinate in $I without {v_q}_(q != p)$ with the *same* constant $0$ for both $a$ and $b$, yielding triples $alpha, beta in {0, 1}^3$. If $alpha != beta$, apply Property (4) of Lemma 3 to ${alpha, beta}$; if $alpha = beta$ (including when $B_j inter {v_q}_(q != p) = emptyset$), pair the common triple $alpha$ with any auxiliary triple $beta' != alpha$ and apply Property (4) to ${alpha, beta'}$ (ignoring $beta'$). In either case, Property (4) yields a single $gamma in {0, 1}^(k - 3)$ (independent of $a$ vs. $b$) with $h|_S (alpha, gamma) = h|_S (beta, gamma) = 0$. Setting $rho|_(B_j)$ accordingly (with $0$ on all padding coordinates of $I$) forces clause $j$ to evaluate to $1$ on both $(a, rho)$ and $(b, rho)$ (any remaining active blocks of clause $j$ are fixed arbitrarily).

  Under $rho$, every clause $j != j^*$ evaluates to $1$ on both $a$ and $b$, while clause $j^*$ evaluates to $0$ on $a$ and $1$ on $b$. Hence $F(a, rho) = 0 != 1 = F(b, rho)$, proving that $F$ is $4$-mixed on $V$ (which immediately implies that $F$ is non-constant and essential in every variable of $V$).

Applying Theorem 1 with $B = 3 m'$ to any $B_2$-circuit $C$ computing $SAT3_n$ (whose restriction computes $F$ with at most $|C|$ gates) yields
$ |C| >= 5/2 N - 6 m' (k + 4) - 1/2. $
By Property (5) of Lemma 3 ($3 u |S_0| <= 2 m$), the number of fixed input bits satisfies
$ n - N = 3 m (w + 1) - 3 (m - |S_0|)(w - 1) = 6 m + 3 u |S_0| <= 8 m. $
Furthermore, $m' <= m$ and $k + 4 = 2 ceil(log_2 u) + 8 <= 2 ceil(log_2 w) + 8$. Substituting these bounds gives
$ |C| &>= 5/2 (n - 8 m) - 6 m (2 ceil(log_2 w) + 8) - 1/2 \
  &= 5/2 n - 12 m ceil(log_2 w) - 68 m - 1/2 >= 5/2 n - 12 m ceil(log_2 w) - 69 m. $
Finally, since $m = n / (3(w + 1))$ and $w = log_2 n - log_2 log_2 n - O(1)$, we have
$ 12 m ceil(log_2 w) + 69 m = (4 + o(1)) (n log_2 log_2 n) / (log_2 n), $
completing the proof of Theorem 2. #h(1fr) $square$

= Independent computational verification

Every finite combinatorial step, union bound, parameter inequality, and embedding property in this paper is independently verified by the accompanying script `verify_threesat_lb.py` (which completes in under one second with exit code `0`):
- *Gate identities (`(M2)`, `(M3)`, Subcase 5a):* Exhaustively checked all $10 times 10 = 100$ non-degenerate $B_2$ gate pairs for `(M2)` (`0` failures), all $32$ opposite-controlling $U_2$ pairs for `(M3)` (`0` failures), and all $2^6 = 64$ polarity combinations in Subcase 5a (`0` cases producing $xor$ or $equiv$; all $64$ yield a single $U_2$-gate of weight $1$).
- *Subcase 5c DAG enumeration:* Exhaustively enumerated all $264$ candidate parent-assignment topologies on $T union Swire$ for $(t, s_w) in {(3, 1), (3, 2), (4, 1)}$ ($t + s_w <= 5$), confirming `0` valid acyclic DAGs satisfying the degree and escape-path invariants.
- *Exact union + Markov bound (Lemma 3):* Verified $Pr[upright("bad face")] + Pr[3 u |S_0| > 2 m] < 0.76 < 1$ across all $w in [30, 200]$, with exact bad-face union bound $7.46 times 10^(-14)$ at $w = 30$ ($u = 29, k = 14$), $4.78 times 10^(-69)$ at $w = 40$, and $4.19 times 10^(-95)$ at $w = 100$, and Markov bound $< 0.750001$.
- *Exact finite-parameter arithmetic (Theorem 2):* Verified in exact integer arithmetic that the unrelaxed Theorem 1 lower bound exceeds $5/2 n - 12 m ceil(log_2 w) - 69 m$ for every $w in [30, 200]$ (maximum true constant deficit $67.52 m <= 69 m$).
- *End-to-end $SAT3$ embedding & ANF degree:* Instantiated the exact `arXiv:2611.30887` Definition 2.1 little-endian, $0$-positive/$1$-negative embedding at $w = 4, u = 2$ with $2$ free clauses ($N = 12$ bits) and compared an exact brute-force $SAT3$ solver against $F(z)$ over all $2^(12) = 4096$ inputs (`0` mismatches, `0` invalid $0^w$ identifiers), and computed the exact $FF_2$ Möbius transform, confirming $degF2 (F) = 12 = N$ with top-degree coefficient $1$.

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] N. Blum. _A Boolean function requiring $3n$ network size._ Theoretical Computer Science 28(3), 1984, pp. 337–345. \
\[2\] E. Demenkov and A. S. Kulikov. _An elementary proof of a $3n - o(n)$ lower bound on the circuit complexity of affine dispersers._ Proceedings of MFCS 2011, LNCS 6907, pp. 256–265. \
\[3\] M. G. Find, A. Golovnev, E. A. Hirsch, and A. S. Kulikov. _A better-than-$3n$ lower bound for the circuit complexity of an explicit function._ Proceedings of the 57th Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2016, pp. 89–98. \
\[4\] J. Li and T. Yang. _$3.1n - o(n)$ circuit lower bounds for explicit functions._ Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC), 2022, pp. 1180–1193 (`arXiv:2111.09753`). \
\[5\] L. J. Stockmeyer. _On the combinational complexity of certain symmetric Boolean functions._ Mathematical Systems Theory 10(1), 1977, pp. 323–336. \
\[6\] T. Yianni and S. Allahyar. _A $(17/7 - o(1))n$ circuit lower bound for binary-encoded 3-SAT._ Preprint, November 2026 (`arXiv:2611.30887`). \
\[7\] C. P. Schnorr. _The combinational complexity of equivalence._ Theoretical Computer Science 1(4), 1976, pp. 289–295; and _The multiplicative complexity of Boolean functions_, AAECC 1988, LNCS 357, pp. 45–58. \
\[8\] A. Kojevnikov and A. S. Kulikov. _Circuit complexity and multiplicative complexity of Boolean functions._ Proceedings of CiE 2010, LNCS 6158, pp. 239–245.
