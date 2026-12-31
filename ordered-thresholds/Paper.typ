#set document(title: "Distinct threshold queries attain the feedback list rate for the adversarial Z-channel", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#align(center)[#text(size: 19pt, weight: "bold")[Distinct threshold queries attain the feedback list rate \ for the adversarial Z-channel]

Daniel Berlin#footnote[The pivot and contraction estimates are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/ordered-thresholds")[github.com/dberlin/random-agent-research/tree/main/ordered-thresholds].] \
17 December 2026]

*Abstract.* A hidden letter lies in an ordered alphabet of size $M$. We ask whether it exceeds a threshold, and an adversary may change up to $t$ YES answers to NO. With $Q$ questions, the list of queried thresholds contains every consistent letter whenever $log_2 M < Q R(t/Q)$, where $R(rho)=(1+rho)log_2(2/(1+rho))+rho log_2 rho$. Deppe, Lebedev, Maringer and Polyanskii attained this rate with unique decoding and unrestricted feedback encoding. We attain it using distinct thresholds and a list of at most $Q$ letters. At any fixed positive error fraction, even the all-NO path requires at least $min(M,t+1)$ letters for distinct thresholds. For a $q$-bit target, $ceil(4q/epsilon^2)$ questions suffice even when a $1-epsilon$ fraction of the answers may be false negatives.

= The search problem

Fix a finite linearly ordered alphabet $X$ of size $M>=1$ and a hidden $x in X$. At each step the questioner chooses a pivot $s in X$ using only earlier replies. A YES requires $s<x$. A NO with $s<x$ is a *miss*; a NO with $x<=s$ is truthful. The budget $t$ bounds the number of misses among all questions, not their proportion among the true YES answers. There is no independence assumption. A list is successful if it contains every target consistent with the replies and the budget.

Write $log$ for the base-two logarithm and put
$ R(rho)=(1+rho) log (2/(1+rho)) + rho log rho, quad 0<=rho<=1, $
with $0 log 0=0$. In particular $R(0)=1$ and $R(1)=0$.

*Theorem 1.* Let $Q>=1$ and $0<=t<Q$ be integers. If $log M < Q R(t/Q)$, a deterministic strategy uses at most $Q$ distinct pivots on every path and succeeds with the list of just those pivots. For $q$ bits in lexicographic order, the work is polynomial in $q$ and $Q$, with no table of size $2^q$.

The list matters. With distinct pivots, on the all-NO path the target of zero-based rank $i$ needs at most $i$ misses: only its $i$ predecessors could have elicited YES. Thus every strategy of this kind needs list size at least $min(M,t+1)$, regardless of its number of questions. At a fixed positive error fraction and positive rate the linear list size in Theorem 1 is of the right order. This observation does not apply to arbitrary subsets or to repeated thresholds.

== Related bounds

Classical binary search with erroneous comparisons includes the work of Rivest et al. [1]. The unrestricted one-directional version is the half-lie game; fixed numbers of lies are treated in [2]. At a fixed error fraction, Deppe, Lebedev, Maringer and Polyanskii [3, Theorem 1] attained $R$ with *unique* decoding and unrestricted feedback encoding. Their Section IV gives a different upper bound and their conclusion conjectures tightness. Without feedback, Polyanskii and Zhang [4, Section VII-C] obtained the same limiting large-list rate: their constant-weight formula (25) is maximized at relative weight $(1+rho)/2$. The fixed-codeword argument there does not directly cover feedback, where which bits are sent may depend on the errors.

#block(breakable: false)[The companion manuscript [5] gives a converse for arbitrary adaptive subset questions. In the present notation, for a guaranteed list bound $L$ it gives
$ log M <= Q R(t/Q) + log L + O(sqrt(Q) log (Q+1)). $]
Thus at a fixed fraction below one, ordered thresholds with polynomial lists attain the unrestricted leading rate. The remainder can dominate $Q R(t/Q)$ when the fraction tends to one. The converse applies to the reply sequence alone; the SAT application below also uses the order on output keys.

Emamjomeh-Zadeh, Kempe and Singhal [6, Section 3] mark and remove heavy medians in a probabilistic graph search. We save and remove *every* queried pivot. An asymmetric quantile makes the remaining weight contract by the same factor for either answer, with no additive rounding term.

= A finite weighted strategy

Let $0<=a<1$ and $c=1/(2-a)$. Start every letter at weight one. If the remaining weight $W=sum_(z in X) w(z)$ is zero, stop. Otherwise take the greatest $s$ such that the weight at or above $s$ reaches $c W$. Write $U$ for the weight strictly above $s$. Then
$ U < c W <= U+w(s). $
Indeed the least letter qualifies, and if there is a successor of $s$, its inclusive tail is $U$. Without a successor, $U=0$. In particular $w(s)>0$.

Record $s$ and ask whether $s<x$. Delete $s$ regardless of the reply. On YES, delete everything below it as well. On NO, retain the lower weights and multiply all strictly higher weights by $a$. Deletion means assigning weight zero, so a deleted letter cannot be chosen again. Stop after at most $Q$ questions and return the recorded pivots.

*Lemma 2 (one step).* Either reply leaves weight at most $c W$.

On YES the new weight is $U$. On NO the loss is
$ w(s) + (1-a)U = (1-a)(U+w(s)) + a w(s) >= (1-a)c W. $
The result follows from $1-(1-a)c=c$. The pivot can be a large atom; it is not split between the two replies.

*Lemma 3 (omitted target).* Start from any nonnegative weights and allow $h$ further questions. For any target $x$ with no false YES, if the output omits $x$ and the realized run makes $j$ misses for $x$, then
$ w(x) a^j <= W c^h. $
Here $0^0=1$. For $h=0$ this is $w(x)<=W$. If the run stops at weight zero, the left side vanishes. Otherwise $x$ differs from the first pivot. On YES it lies strictly above that pivot and keeps its weight. On NO it is discounted exactly when the reply is a miss. If $d$ is the first miss indicator, its new weight is $w(x)a^d$ and the remaining run makes $j-d$ misses. Apply induction to the remaining $h-1$ steps and Lemma 2 to the first step. This proves the inequality even for runs ending early.

*Proof of Theorem 1.* It suffices that $M c^Q < a^t$. An omitted admissible target would contradict Lemma 3 since $a^j>=a^t$ for $j<=t$. For $rho=t/Q$ take
$ a=(2 rho)/(1+rho), quad c=(1+rho)/2. $
For $0<rho<1$ the logarithm of $a^t/c^Q$ equals $Q R(rho)$. These parameters maximize $log(2-a)+rho log a$: the derivative has the sign of $2 rho-(1+rho)a$. At $rho=0$ take $a=0$. This proves the search guarantee in Theorem 1. If exactly $Q$ distinct questions are required and $M>=Q$, append unused thresholds after early termination. Keep the original list or include these extra pivots; either choice works because the initial segment already succeeded under the full budget. Exactly $Q$ distinct pivots are impossible for $M<Q$.

*Example.* With $M=8$, $Q=7$ and $t=1$, use $a=1/4$ and $c=4/7$. Number the letters from zero. For target 6, miss the first YES and answer truthfully thereafter. The pivots are $3,1,2,5,6,7$ and the replies are NO, YES, YES, YES, NO, NO. After the first NO the three lower letters have weight one each and the four higher letters have weight $1/4$ each. The fifth question records the target and then deletes it. The sixth empties the support. Returning just a final surviving letter would not work.

== Arithmetic and the near-total error regime

Identify the letters with consecutive integers. The previous pivots cut the unrecorded letters into at most $Q+1$ intervals, each of constant weight. Store their endpoints and weight exponents, with a separate zero flag. A scan from the upper end, followed by integer division within the crossing interval, finds the pivot. Splitting this interval and updating on each side preserves the representation. For $a=u/v$ in lowest terms all weights share denominator $v^Q$, since each nonzero weight has the form $a^i$ for $0<=i<=Q$. With the displayed rational parameters all scaled masses and the comparisons to $c W$ require $O(q+Q log(Q+1))$ bits. This proves the claimed polynomial work.

For $0<rho<=1$ one has $R'(rho)=log((2 rho)/(1+rho))$ and
$ R''(rho)=1/(rho(1+rho) ln 2) >= 1/(2 ln 2). $
Since $R(1)=R'(1)=0$, integration and continuity give $R(1-epsilon)>=epsilon^2/(4 ln 2)$ for $0<=epsilon<=1$. Thus for $q>=1$ and $0<epsilon<=1$ we may take
$ Q=ceil((4q)/epsilon^2), quad t=floor((1-epsilon)Q). $
Indeed $Q R(t/Q)>=q/(ln 2)>q$. This is a finite guarantee, including for inverse-polynomial $epsilon$.

= Turning an oracle transcript into a threshold

Fix an input and a random tape $r$ of a polynomially clocked machine with a SAT decision oracle. Use a uniform upper bound $q$ on its answer bits, padding every execution after termination by dummy unsatisfiable questions. The clock applies also to speculative answer strings. If a simulation times out, assign it the abstention output. Write $T$ for the true $q$-bit answer transcript, with YES encoded as one.

Call $z$ *feasible* if a replay with answers $z$ has a supplied satisfying assignment for every YES it uses, including in the padding. A NO requires no certificate. The transcript $T$ is feasible and is lexicographically greatest among feasible strings. At the first divergence of any larger string, the same question is asked as on the true path, but the larger string asserts a YES to an unsatisfiable question. This is the oracle optimization observation of Krentel [7, Theorem 3.1]; see also Hirsch [8, Lemma 3.1] for the use of a common witness.

For each threshold $s$ form the CircuitSAT instance
$ C_(r,s) = [exists z>s : z " is feasible"]. $
The inputs to the circuit are the answer string and a fixed-width array of certificate slots; replay, comparison and checking take polynomial time. Thus $C_(r,s)$ is satisfiable exactly when $s<T$. Moreover *one assignment* works for every satisfiable threshold with this input and tape: take $T$ and witnesses for its YES answers, with unused slots filled arbitrarily. Use the same input layout throughout and put the literal bits of $s$ in fixed positions of the comparator circuit. Distinct thresholds then give distinct circuit encodings, not necessarily different Boolean functions. Using circuits avoids threshold-dependent auxiliary gate assignments in a formula conversion.

*Theorem 4 (selectable output).* Suppose well-formed output keys have an efficiently decidable domain and an efficiently comparable linear order. On the fixed tape suppose truthful execution outputs the global least key $D$. Under Theorem 1's numerical condition with $M=2^q$, at most $Q$ distinct adaptive CircuitSAT questions suffice to recover $D$ despite up to $t$ false negatives and no false positives.

Use $C_(r,s)$ in the threshold strategy. Replay all listed answer strings on $r$, discard abstentions and ill-formed keys, and return the least remaining key, abstaining if none remains. The true transcript occurs in the list, so $D$ is present. No speculative replay can beat it, even if that replay is infeasible. We need neither to recognize the true transcript nor to certify a NO. The global minimum hypothesis is essential to this selection argument: if only a correct output on the true path is promised, a smaller incorrect key could also appear. The questions here are redesigned thresholds, not repetitions of queries on the original path.

== A source of successful tapes

For completeness, the minimum of a polynomial-time linear order on $m$-bit keys can be found with a clocked zero-error randomized SAT-oracle procedure. Start with any key. Given a current key, test for a predecessor by SAT. If none exists, return the key. Otherwise let $S$ be all its predecessors. For every $i=1,...,m+1$ draw a fresh uniform affine hash from $m$ bits to $i$ bits over the binary field. Use SAT and prefix search to recover one member of $S$ hashing to zero whenever one exists. Keep the least recovered key, or the current key if none was recovered.

Some $i$ has $2|S|<=2^i<4|S|$. Each member of the first $ceil(frac(abs(S), 2))$ positions of $S$ lands alone in the zero bucket with probability at least $2^(-i) (1-(|S|-1)2^(-i))$ by pairwise independence. These events are disjoint, so with probability at least $1/16$ the one-based rank falls by at least a factor two. No update worsens the rank. Use $m$ phases, each of $ceil(16 ln((m+1)/eta))$ rounds for $0<eta<1$. A phase starting above rank one fails to halve the starting rank with probability at most $eta/(m+1)$ by conditioning on its previous rounds. Test minimality once more at the end and abstain if necessary. The probability of abstention is at most $eta$. The clock is polynomial in $m$, the comparison cost and $log(1/eta)$; one may round the phase length up using integer bit lengths. This gives the required tapes without assuming a way of computing ranks.

= A conditional sampling consequence

Let $N$ be a unary size parameter. Consider a uniform family of polynomial-time orders as above on polynomially many *bits*, with minimum $D_N$. We use the following explicit hardness premise on designated lengths: for each fixed uniform randomized polynomial-time printer and each constant $k$, the probability of printing $D_N$ is below $N^(-k)$ at all sufficiently late designated lengths. The lengths may be taken from common intervals if the premise holds there. The sampler need not recognize them.

*Theorem 5.* Fix positive integers $A,D,b,k,d$. There is a polynomial-time sampler of a public tape and $Q$ distinct threshold circuits with their successive public histories. With probability at least $1-N^(-k)$ at sufficiently late designated lengths, more than $(1-N^(-d))Q$ of the circuits are simultaneously:

+ satisfiable, with a common assignment;
+ such that no program and advice of combined length at most $floor(A log N)$, run for $N^D$ steps on the public data at that query, produces a verified witness with probability at least $N^(-b)$.

The probability in the second item uses fresh program coins for the fixed history. Public data include $1^N$, the tape, the current threshold and circuit, and the preceding questions, answers and disclosed witnesses. The description may be selected separately for each realized query.

*Proof.* Use the minimum procedure with abstention at most $N^(-k-2)$. Pad its transcript to a polynomial bound $q>=N$ and use Section 2 with $epsilon=N^(-d)$; then $2^q>=Q$ eventually, so unused thresholds can pad the interaction. At each actual question enumerate the allowed descriptions. Try each independently $N^(b+1)$ times, verify the proposed assignments, and answer YES with a disclosed witness if one was found. Otherwise answer NO. The clock, number of descriptions and repetitions are all polynomial for these fixed parameters.

Conditioned on any preceding history, if some allowed description has success at least $N^(-b)$, the chance that the portfolio misses is at most $exp(-N)$. A union bound over the realized steps costs at most $Q exp(-N)$; there is no union over potential histories. Call the resulting exceptional event a detection failure. No answer can be a false positive.

The sampler followed by the replay rule is itself a fixed polynomial-time printer. Outside detection failure and abstention of the truthful computation, if there were at most $t$ misses it would print $D_N$. By the premise with exponent $k+2$, the chance of this output is below $N^(-k-2)$ eventually. Thus except with probability at most $2 N^(-k-2)+Q exp(-N)$ there are more than $t$ misses and every missed circuit satisfies both items. The strict count follows by the floor in $t$. This proves the theorem.

== An example of the premise

Here is a sufficient compression hypothesis, stated separately to make the conditional step explicit. Let $N=2^m$ and let $f_N$ map $N/2$ bits to the $N$-bit truth table of an encoded circuit on $m$ inputs, with malformed descriptions mapped to a fixed default table. Suppose that for every fixed unary polynomial-time randomized table generator, on all sufficiently late designated lengths any table it outputs with probability at least $2/3$ belongs to the image of $f_N$. This is a length-by-length condition: the generator need not concentrate at other lengths. The designated lengths could, for example, be the powers of two in a common sequence of intervals $[B_j,B_j^(d_j)]$ with $B_j,d_j$ tending to infinity. No synthesis algorithm is needed.

By the forest construction of Korten and Pitassi [9, Lemmas 11–12], there is an efficiently comparable order whose least key yields a string missing from this image. In this application the forest is valid by construction, so the preliminary search for an invalid forest in Lemma 12 is unnecessary. Briefly, traverse a complete binary tree of depth $N/2$ in postorder. A state stores the position and the stack of completed subtree labels, allowing $N/2+1$ slots. Reversing a merge expands a label with $f_N$; reversing a leaf pops its label. Earlier stacks can be recovered by expanding only along the boundary of the desired prefix: completed subtrees wholly inside are kept, those wholly outside are dropped, and only the subtree straddling the cut needs descent. Thus ancestor access takes polynomial time.

At leaf $z$ prescribe the complement of the label obtained by expanding root label $z$ along path $z$. At a merge permit exactly a label expanding to the two top labels. These permitted children are blue; place their subtrees before the parent and the other subtrees after it, breaking sibling ties lexicographically. Include a virtual root and put unused encodings last. An ancestor test and binary search for the first divergence compare keys. A minimum cannot have a red ancestor edge or a blue child. It cannot complete the tree either, since its root label would violate the prescription at the corresponding leaf. It therefore stops just before an impossible merge, exposing a missing pair of labels.

If a printer produced this minimum with inverse-polynomial probability infinitely often on the designated lengths, repeat independently a sufficiently large polynomial number of times and take the least well-formed result. With probability at least $2/3$ on those lengths this recovers the minimum. Decoding the pair, with a default output elsewhere, contradicts the compression hypothesis. This proves the premise for that order. For common intervals the same reasoning applies to each fixed choice of clocks, with the cutoff allowed to depend on that choice.

The sampler depends on the resource bounds. Its guarantee concerns the histories it generates, and the error budget counts misses on the realized path. In the witness-finding model of Kawachi, Rossman and Watanabe [10, Definition 4], the budget instead counts the fraction of the query domain corrupted.

= Formalization

`OrderedThresholds.lean` uses rational weights. `pivot_exists` and `contract` give the pivot and the two contraction inequalities. For every reply tape, `distinct` proves nonrepetition and the length bound. `survival` proves Lemma 3, and `ordered_search` proves simultaneous inclusion of every consistent target under the finite power inequality. `fraction_search` specializes this result to an alphabet of size $2^q$ and the rational parameters of Theorem 1.

= References

#let refitem(i, authors, title, url) = block(above: 0.5em, below: 0.5em)[\[#i\] #authors #link(url)[#emph(title)] ]
#refitem(1, "R. L. Rivest, A. R. Meyer, D. J. Kleitman, K. Winklmann and J. Spencer.", "Coping with Errors in Binary Search Procedures. JCSS, 1980.", "https://people.csail.mit.edu/rivest/pubs/RMKWS80.pdf")
#refitem(2, "I. Dumitriu and J. Spencer.", "A Halfliar’s Game. Theoretical Computer Science, 2004.", "https://www.sciencedirect.com/science/article/pii/S0304397503005887")
#refitem(3, "C. Deppe, V. Lebedev, G. Maringer and N. Polyanskii.", "Coding with Noiseless Feedback over the Z-channel. Version 2, 2021.", "https://arxiv.org/abs/2007.04026v2")
#refitem(4, "N. Polyanskii and Y. Zhang.", "Codes for the Z-channel. Version 3, 2023.", "https://arxiv.org/abs/2105.01427v3")
\[5\] _Subexponential lists preserve the zero-error capacity of the adversarial Z-channel with feedback._
#refitem(6, "E. Emamjomeh-Zadeh, D. Kempe and V. Singhal.", "Deterministic and Probabilistic Binary Search in Graphs. Version 3, 2017.", "https://arxiv.org/abs/1503.00805v3")
#refitem(7, "M. W. Krentel.", "The Complexity of Optimization Problems. JCSS, 1988.", "https://doi.org/10.1016/0022-0000(88)90039-6")
#refitem(8, "E. A. Hirsch.", "A Note on Input-Oblivious Unambiguous Hierarchies. ECCC TR26-352, 2026.", "https://eccc.weizmann.ac.il/report/2026/352/")
#refitem(9, "O. Korten and T. Pitassi.", "Strong vs. Weak Range Avoidance and the Linear Ordering Principle. ECCC TR24-076, 2024.", "https://eccc.weizmann.ac.il/report/2024/076/")
#refitem(10, "A. Kawachi, B. Rossman and O. Watanabe.", "Query Complexity and Error Tolerance of Witness Finding Algorithms. ECCC TR12-002, revision 3.", "https://eccc.weizmann.ac.il/report/2012/002/revision/3/")
