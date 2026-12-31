#set document(title: "The first 2⁻ᵏ fraction of a succinct order determines a hard truth table of length Θ(k)", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#align(center)[#text(size: 19pt, weight: "bold")[The first $2^(-k)$ fraction of a succinct order determines \ a hard truth table of length $Theta(k)$]

Daniel Berlin#footnote[The two-factor rank formula and forced prefix inequality are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/rank-prefixes")[github.com/dberlin/random-agent-research/tree/main/rank-prefixes].] \
17 December 2026]

*Abstract.* Korten and Pitassi [2] obtain hard Boolean functions from exact minima of efficiently comparable orders. We construct a uniform family of orders on $Theta(N)$-bit keys in which every key in the first $2^(-k)$ fraction determines the same truth table of length $b=Theta(k)$ requiring more than $b/log b$ gates over the full binary basis. One order works for every sufficiently large $k<=N$. We take a lexicographic product of the range-avoidance orders of [1]. Their linear key length lets us force all the components through length $b$ with $4b+O((log b)^2)$ bits of prefix. If a randomized polynomial-time sampler reaches the first $2^(-N^epsilon)$ fraction with inverse-polynomial probability at every sufficiently large power of two $N$, for fixed rational $0<epsilon<=1$, a language in BPE requires more than $2^m/m$ gates at every sufficiently large input length $m$.

= Introduction

Write $log$ for the base-two logarithm. A key's *rank* counts all keys at or before it, including the key itself. For an order on $M$ keys a hit at fraction $delta$ means rank at most $delta M$, with the integer cutoff rounded down. Thus even when $delta M$ is an integer we do not include the next key. We measure circuit size by the number of gates over the full binary Boolean basis, with unrestricted fan-out. A $b$-bit truth table, $b=2^m$, lists the outputs on $m$-bit inputs in lexicographic order. Write $L(T)$ for its minimum circuit size.

*Theorem 1.* There are uniform orders $P_N$ on all strings of length $M_N=Theta(N)$, one for each positive integer $N$, and fixed tables $T_b$ indexed by powers of two. The key length and comparison are computable in time polynomial in $N$. For every sufficiently large $b$,
$ L(T_b) > floor(b / log b). $
The least key of $P_N$ yields all $T_b$ with $b<=N$. More generally, there are cumulative costs $J_b=4b+O((log b)^2)$ such that for every integer $0<=k<=M_N$,
$ "rank"_(P_N)(x) <= 2^(M_N-k) quad ==> quad x " determines all " T_b " with " b<=N " and " J_b<=k. $
The extraction takes polynomial time given $1^N$ and $x$, without testing the rank. For $k<=N$ tending to infinity the largest guaranteed $b$ is $Theta(k)$.

*Comparison with earlier work.* Korten and Pitassi [2] use the minimum of an efficiently comparable order to obtain a hard function. Chen, Hirahara, Li and Ren [3] use a truth-table generator for symmetric exponential time, and Hirsch, Volkovich and Williams [6] use minima common to a whole input length. The key length matters when the rank guarantee falls short of the minimum. Li [4, Lemma 3.7] describes a tree history with $O(n log T)$ bits at $log T=Theta(n)$. Allocating $Theta(b^2)$ bits per component in our product would force tables only through length $Theta(sqrt(k))$. The $2b+O(log b)$ bits per component supplied by [1] give length $Theta(k)$ instead.

= The component orders

*Input from [1].* Given a Boolean circuit $g$ taking $n>=1$ bits to $n+1$ bits, there is a uniform total order on binary keys of length $2n+O(log(n+1))$ whose least key decodes to a string outside the image of $g$. Length computation, comparison and decoding take polynomial time in the circuit description and $n$. In particular, the order compares every pair of keys; we need no oracle deciding whether a proposed key represents a valid history.

== Encoding small circuits

For each $b=2^m$ we need a polynomial-time map $g_b$ from $b-1$ bits to $b$ bits covering the truth tables of all sufficiently small circuits. We specify the encoding to make the leading constant in the hardness bound explicit. The following is the stack-program argument of Frandsen and Miltersen [5, Algorithm 1] with a fixed field layout.

*Lemma 2.* For $m>=256$ put $s=floor(2^m/m)$ and $q=m-7$. One can cover all circuits with at most $s$ gates using at most $2^m-1$ bits.

*Proof.* Starting at the output, recursively compute the two arguments of a gate before emitting its operation. For an input or an already computed gate, emit a push of its index instead. Number gate results in order of computation after the $m$ inputs. An operation pops the two arguments in the prescribed order, stores its result and pushes it. Thus each reachable gate contributes one operation. With $r$ operations there are exactly $r+1$ pushes: the stack grows by one on a push, shrinks by one on an operation and ends with one entry. If $r<s$, repeatedly push the first input and apply the projection retaining the old top, until there are $s$ operations.

Use one tag per instruction, four bits per operation and $q$ bits per zero-based index. In fact $m<=s$ since $m^2<=2^m$, and $m+s<=2s<=2^(m-7)$ since $m>=256$. The total is
$ (2s+1)+4s+(s+1)(m-7) = s m + m - s - 6 <= 2^m-1. $
The unused bits may be zero. Check the tag counts, stack discipline and availability of referenced values; use the all-zero table for any malformed code. Evaluating a valid program on all $b$ inputs takes polynomial time in $b$. This proves the lemma.

For $m<256$ use the constant all-zero map. The maps are uniform and can be compiled into circuits of size polynomial in $b$ by unrolling the stated computation. For $b>=2$ apply [1] with $n=b-1$. Choose one fixed positive integer $c$ large enough to use exactly
$ ell_b=2b+c(m+1) $
bits at every scale, appending surplus bits as a least-significant lexicographic tie-breaker ignored by the decoder. For $b=1$ use ordinary lexicographic order on $ell_1$ bits and decode the table $1$, which is outside the singleton image. Denote the order by $Q_b$, its least key by $u_b$, and the decoding of $u_b$ by $T_b$. The choice of component does not depend on the larger parameter $N$. Lemma 2 and avoidance give the claimed strict lower bound. The standard asymptotic maximum is $(1+o(1))2^m/m$ [5].

= Counting a prefix exactly

*Lemma 3.* In the lexicographic product of two nonempty finite linear orders $A,B$, with $A$ more significant,
$ "rank"(a,b) = ("rank"_A (a)-1) abs(B) + "rank"_B (b). $
Consequently the first $abs(B)$ keys are exactly the pairs with least first coordinate. If $abs(A)=2^j$ and $j<=k$, every hit at fraction $2^(-k)$ has that coordinate.

*Proof.* Every strictly earlier first coordinate supplies a full block, and the current block contributes precisely its inclusive prefix through $b$. The first key of the second block, if present, has rank $abs(B)+1$. Finally $2^(-k) abs(A) abs(B)<=abs(B)$. This also explains why zero-based rank with a non-strict inequality would be wrong at the boundary.

*Proof of Theorem 1.* Take the lexicographic product of $Q_1,Q_2,Q_4,...$ through the largest power of two not exceeding $N$, in that order of significance. Split a key at the known field boundaries and compare the first differing component. Through $b=2^m$ the aggregate length is
$ J_b = sum_(i=0)^m ell_(2^i) = 4b-2 + c (m+1)(m+2)/2. $
In particular, with $D=2+c$ we have $ell_b<=D b$ and $J_b<=2D b$. The largest scale exceeds $N/2$, so $N<=M_N<=2D N$. Computing all component sizes, comparisons and decodings takes polynomial time in $N$.

Split the product after scale $b$, taking a singleton suffix at the end. Lemma 3 with $j=J_b$ forces the entire first factor to be its least key if $J_b<=k$. A least tuple is coordinatewise least, since replacing any nonminimal coordinate by a smaller one would improve the tuple. Conversely the tuple of least keys is least. Thus the first $2^(-J_b)$ fraction consists exactly of the keys whose fields through scale $b$ are $u_1,...,u_b$ at the indicated powers of two.

For $2D<=k<=N$ let $b$ be the largest power of two with $2D b<=k$. Then
$ J_b<=2D b<=k<4D b, quad b<=N. $
This gives the asserted lower scale; the upper bound follows from $J_b>=2b$. The conservative cutoff $2D b$ will suffice below.

= Sampling on specified lengths

Fix a rational $epsilon=p/q$ with positive integers $p<=q$, and set $k(N)=floor(N^epsilon)$. For $k(N)>=2D$ let $b(N)$ be the largest dyadic $b$ with $2D b<=k(N)$, using $b(N)=1$ below this range. This is uniform: compare $(2D b)^q$ with $N^p$ using integers. Thus $b(N)=Theta(N^epsilon)$; the dyadic rounding need not give an asymptotic ratio of one. We shall only use the implication
$ 2^(-N^epsilon) <= 2^(-k(N)). $
The sampler's success is a mathematical condition; extraction requires only integer arithmetic and key comparisons.

*Theorem 4 (lengthwise extraction).* Let $S$ be any set of positive integers. Fix a uniform randomized polynomial-time algorithm $A$ on $1^N$ and an integer $a>=0$. At each $N$ let $h(N)$ be its probability of outputting an $M_N$-bit key of rank at most $2^(M_N-N^epsilon)$. There is one unary randomized polynomial-time printer $G$, depending on $A,a,epsilon$ but not on $S$, such that at every sufficiently large $N in S$ with $h(N)>=N^(-a)$,
$ Pr[G(1^N)=T_(b(N))]>=2/3. $
The same run can print the entire forced prefix of keys through $b(N)$ with this probability.

*Proof.* Run $A$ independently $2N^a$ times, retain the least correctly sized key seen, and decode the indicated component. Use a fixed table of the required length if no key is retained. The probability of no hit is at most $(1-h(N))^(2N^a)<=exp(-2)<1/3$ at the stated parameters. With a hit, the retained key has no greater rank, so Theorem 1 gives the same prefix on every such run. Neither the sampler nor its individual keys need be reproducible. The printer need not recognize success, and no membership test for $S$ is required.

== Exactly where compression enters

For clarity, consider the following purely existential hypothesis $C$ on the designated parameters, for this fixed $epsilon$:

#block(inset: (left: 1.3em, right: 1.3em))[For each fixed unary randomized polynomial-time printer $G$ of $b(N)$ bits, there is $N_0(G)$ such that at each $N in S$ with $N>=N_0(G)$, every table printed with probability at least $2/3$ has a circuit of size at most $floor(b(N)/log b(N))$.]

Only large $N$ matter. It suffices even to require membership in the image of $g_(b(N))$ in place of the size bound. The hypothesis does not ask for an algorithm finding a circuit, a short description of the printer's history, or concentration on any other inputs.

*Corollary 5.* Under $C$, for each fixed $A$ and every integer $a>=0$, eventually on $S$ we have $h(N)<N^(-a)$.

Otherwise Theorem 4 supplies a fixed printer contradicting $C$ on an unbounded subset of $S$. The cutoff can depend on $A,a,epsilon$. In particular the proof does not replace an assumption about all late designated lengths by one about infinitely many unspecified lengths. For common intervals one can take $S$ to be their union, or its intersection with the powers of two, with the stated eventual quantifier.

== If compression is indexed by table length

Suppose instead that $C$ is available for printers taking $1^b$ and printing $b$ bits, eventually on a designated set $U$ of dyadic table lengths. The same conclusion holds on the parameters with $b(N) in U$. Indeed, on $1^b$ for $b>1$, enumerate all positive $N$ with
$ (2D b)^q <= N^p < (4D b)^q. $
These are exactly the parameters selecting $b$, and all are polynomially bounded in $b$ for fixed $epsilon$. For each $N$, run the repeated sampling procedure and retain its candidate *key field* for $Q_b$ if present. Take the least such field in $Q_b$ across the runs and decode it. Use a default table if necessary. A hit at even one of the parameters contributes the absolute minimum $u_b$; arbitrary other samples cannot defeat it. This is a single polynomial-time printer on $1^b$, extended by default on other lengths. It needs no advice telling it which $N$ works.

For example, if $U$ contains the powers of two in common intervals $[B_j,B_j^(d_j)]$ with $B_j,d_j$ tending to infinity, then all sufficiently late intervals of parameters satisfying
$ (4D B_j)^(1/epsilon) <= N <= (2D B_j^(d_j))^(1/epsilon) $
select table lengths inside those intervals. This follows from $2D b(N)<=N^epsilon<4D b(N)$. The adjustment of endpoints is essential: compression at length $N$ alone is not automatically compression at length $b(N)$.

#pagebreak(weak: true)
= Reindexing to a language

*Theorem 6 (no compression premise).* If for some fixed $A,a,epsilon$ the inequality $h(N)>=N^(-a)$ holds at every sufficiently large $N$, then there is a language in BPE whose restriction to each sufficiently large input length $m$ requires more than $floor(2^m/m)$ gates. It suffices to assume the sampling bound at all sufficiently large powers of two.

*Proof.* Put $b=2^m$, choose a fixed integer $r$ with $2^r>=2D$, and take
$ N_m=2^(ceil(q(m+r)/p)). $
Then $N_m^epsilon>=2^(m+r)>=2D b$, so the prefix through $b$ is forced even if the conservative choice $b(N_m)$ is larger. On an $m$-bit input run the repeated sampler on $1^(N_m)$, decode the field at $b$ and return the bit indexed by the input. The time is polynomial in $N_m$, hence $2^(O(m))$, and the probability of returning the correct bit of $T_b$ is at least $2/3$ for every sufficiently large $m$. Define the language by these tables and hardwire the finitely many small lengths. This is bounded-error randomized time $2^(O(m))$, and Lemma 2 gives the size bound.

The quantifier on lengths distinguishes Theorem 6 from Theorem 4. Success on a set $S$ gives a printer at the successful parameters. The choice of $N_m$ above uses success at a prescribed power of two for each sufficiently large $m$.

= Formal verification

In Lean, `RankPrefixes.lean` proves the two-factor rank formula, the exact inclusive boundary of the first block and the forced prefix inequality. `split_minimum` proves coordinatewise minimality, and `sample_prefix` proves that minimizing a finite sample containing a hit recovers the least first coordinate. `cumulative_cost` and `scale_budget` bound the prefix length and cutoff. `coding_budget` proves the two numerical inequalities for the stack layout at $m>=256$.

= References

#let refitem(i, authors, title, url) = block(above: 0.5em, below: 0.5em)[\[#i\] #authors #link(url)[#emph(title)] ]
\[1\] _Range avoidance reduces to linear ordering on $2n+O(log n)$-bit keys._
#refitem(2, "O. Korten and T. Pitassi.", "Strong vs. Weak Range Avoidance and the Linear Ordering Principle. ECCC TR24-076, 2024.", "https://eccc.weizmann.ac.il/report/2024/076/")
#refitem(3, "L. Chen, S. Hirahara, Z. Li and H. Ren.", "Symmetric Exponential Time Requires Near-Maximum Circuit Size. Journal draft, 2025.", "https://hanlin-ren.github.io/files/pdf/CHLR_S2E_journal.pdf")
#refitem(4, "Z. Li.", "Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform. 2023.", "https://arxiv.org/abs/2310.17762")
#refitem(5, "G. S. Frandsen and P. B. Miltersen.", "Reviewing Bounds on the Circuit Size of the Hardest Functions. BRICS RS-05-9, 2005.", "https://www.brics.dk/RS/05/9/BRICS-RS-05-9.pdf")
#refitem(6, "E. A. Hirsch, I. Volkovich and R. Williams.", "Input-oblivious complexity classes in the second level of the Polynomial Hierarchy. ECCC TR26-250, revision 2, 2026.", "https://eccc.weizmann.ac.il/report/2026/250/revision/2/")
