#set document(title: "A square-root gap separates two space regimes for testing distance to small circuits", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let opt = math.upright("OPT")
#let gap = $min {K, (K/g)^2}$

#align(center)[#text(size: 19pt, weight: "bold")[A square-root gap separates two space regimes \ for testing distance to small circuits]

Daniel Berlin#footnote[Both one-pass bounds in lexicographic order are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/noisy-distance")[github.com/dberlin/random-agent-research/tree/main/noisy-distance].] \
19 December 2026]

*Abstract.* Distinguishing a truth table within $K$ errors of a small circuit from one at least $K+g$ errors from every such circuit takes #gap bits in one lexicographic pass, up to factors polynomial in $log N$. Here $N=2^n$ is the table length, the gate budget lies between $n$ and a fixed polynomial in $n$, and $1 <= g <= K <= 2^floor(n/4)$. The lower bound allows randomization. The upper bound is deterministic. Earlier methods merge exact circuit descriptions of adjacent blocks. We allow errors in each block: below $g=sqrt(K)$, listing the errors is essentially optimal, while above it a short signed sample suffices. For the lower bound we make the unread part of the table force a particular circuit. Its errors on the part already read then reveal the sign of a chosen Walsh coefficient.

= The memory needed to tolerate errors

A table at distance $K$ from a circuit can be described by the circuit and $K$ addresses. But when the first half of the table has arrived we do not know which circuit will be best for the whole table. Even if we could find the best circuit for each half, its error count would not tell us how well a different circuit fits that half.

Let $N=2^n$. The input consists of the $N$ bits of a Boolean function $f$ in lexicographic order. Let $H$ be the functions computed using at most $s$ two-input AND and OR gates and unary NOT gates in total. Constants and input wires are free; gates can be reused. Write
$ opt(f) = min_(h in H) |{x : h(x) != f(x)}|. $
A machine with $B$ bits of memory has at most $2^B$ states. Its next state may depend on the address and the bit read. It gives one answer at the end. For the space bound we place no restriction on the transition functions. Randomness selects a deterministic machine independently of the table.

*Theorem.* Let $n <= s <= n^c$ for a fixed $c >= 1$. For all sufficiently large $n$ and all integers $1 <= g <= K <= 2^floor(n/4)$, put $T=min {K,(K/g)^2}$. To distinguish $opt(f) <= K$ from $opt(f) >= K+g$:

- every one-pass machine with error at most $1/3$ on each promised input needs $Omega(T)$ bits;
- a deterministic one-pass machine uses $T dot (log N)^(O_c(1))$ bits.

The gate budget is the same in the two cases. For example, at $K=N^(1/4)$ when $4$ divides $n$, a gap of one needs $Omega(N^(1/4))$ bits. A gap of $K/10$, rounded up, needs only a polynomial in $log N$ bits. Neither statement assumes a separation of complexity classes.

= A suffix that forces the circuit

Put $p(n,s)=(s+1)(2(n+s+2)+2)$. There are at most $2^p$ functions in $H$, where $p=p(n,s)$: record the type and two predecessors of each gate, allowing unused gates, and the output wire. Put $q=floor(n/10)$. We use only $n >= 100$ and $p(q,s)<2^q$ in addition to the stated lower bound on $s$. Thus some function on $q$ inputs needs more than $s$ gates.

*Scales.* Write $L=min {K,floor(K/g)^2}$. Let $m=2^a$ be the largest power of two at most $max {1,floor(L/4096)}$. Choose $D=2^d$ so that
$ K+g < m D <= 2(K+g). $
Then $L <= 8192m$, $4a+4 <= n$, and $a+d <= floor(n/4)+2$. If $m>1$, set $W=K+g-m D/2$; otherwise set $W=0$. In both cases $0 <= W <= m D$.

*Exact size.* Split the input into fields in the following order. The first field uses all remaining bits.

#align(center)[#table(columns: 8, align: center, stroke: none, inset: (x: 6pt, y: 4pt),
  table.hline(), [field], [$u$], [$z$], [$b$], [$y$], [$e$], [$x$], [$v$],
  table.hline(stroke: 0.45pt), [bits], [$t$], [$2q+3$], [$1$], [$q$], [$1$], [$a$], [$d$], table.hline())]

For each $i in {0,1}^a$ we need a function $h_i$ ignoring $u$ and $v$, of circuit size exactly $s$, such that
$ h_i (0,0,0,e,x,v) = (not e) and (i dot x mod 2), $
where the omitted argument is $u$. Start with the right side gated by $not b$. This costs at most $4a+3$ gates since XOR costs four. When $b=1$, change the zero function on $y$ into a function requiring more than $s$ gates, one positive minterm at a time. Adding a minterm gated by $b$ costs at most $2q+1$ additional gates. Immediately before the first size of at least $s$, the shortfall is at most $2q+1$. OR the function with that many fresh $z$ bits. Each increases minimum size by exactly one: setting it to zero removes at least its first incident gate in a minimum circuit and recovers the old function. This interpolation argument uses no efficient construction of a hard function \[1\].

*The cut.* Alice supplies the initial block $u=z=b=y=0$. On $e=0$ she writes the bit with sign $X_x in {-1,1}$, repeated $D$ times, using the convention $(-1)^"bit"$. On $e=1$ she puts ones at any fixed $W$ positions and zeros elsewhere. Bob, knowing $i$ but not $X$, supplies $h_i$ everywhere after this block. Write $A_(i x)=(-1)^(i dot x)$ and $S=A X$. The loss of $h_i$ is exactly
$ W + D dot (m-S_i)/2. $

There are more than $K+g-1$ nonzero settings of $u$, since $t=n-3q-5-a-d$ and $2^t>K+g$. A circuit with fewer than $K+g$ errors must agree perfectly on one such slice. Restricting to the slice leaves a function of minimum size $s$. Any use of a selector bit in the output circuit would remove at least one gate on restriction. Hence the circuit ignores the selector and computes $h_i$ everywhere. This is why the loss of one prescribed circuit determines the answer even though the minimum ranges over *all* size-$s$ circuits.

For $m>1$ we have $64g sqrt(m) <= K < m D$. Thus $S_i >= sqrt(m)/16$ implies loss at most $K$, while $S_i <= -sqrt(m)/16$ implies loss at least $K+g$. For $m=1$ the two losses are zero and $D>K+g$.

= How many signs can a state predict?

Let $X$ be uniform on ${-1,1}^m$. Encode the machine’s answer to suffix $i$ by $Y_i=1$ for the near case and $-1$ otherwise. Correctness gives conditional expected reward $Y_i S_i$ at least $|S_i|/3$ when $|S_i|>=sqrt(m)/16$. Elsewhere the reward is at least $-|S_i|$. Since $S_i$ is a sum of independent fair signs, its second moment is $m$ and its fourth moment is $3m^2-2m$. Hölder’s inequality gives $bold(E)|S_i|>=sqrt(m/3)$. Consequently
$ bold(E) ⟨ Y,A X ⟩ >= (1/(3 sqrt(3))-1/12) m^(3/2) > m^(3/2)/10. $

Fix the random tape. Each possible state at the cut specifies a vector of answers to all $m$ suffixes. There are at most $2^B$ such vectors. For each fixed vector $y$, Walsh orthogonality gives $norm(A^⊤ y)_2=m$. Independence and $cosh u <= exp(u^2/2)$ bound the exponential moment of $⟨ y,A X ⟩$ at $lambda>0$ by $exp(lambda^2 m^2/2)$. Bounding the exponential of the maximum by the sum and optimizing in $lambda$ gives
$ bold(E)_X max_y ⟨ y,A X ⟩ <= m sqrt(2B ln 2). $
This holds for every tape and hence for their mixture. We obtain $m=O(B)$ and therefore $T=O(B)$, since $T<=4L$. The restriction to Walsh rows matters: a general Gap-Hamming lower bound \[2\] allows Bob to use strings that may themselves need large circuits.

= Keeping the errors without keeping the table

We merge adjacent blocks of equal length. A block at level $ell$ contains $2^ell$ addresses. The streaming machine retains at most one completed block at each level. If a summary needs $b$ bits, $(n+1)(b+1)$ bits suffice, including the indications of which levels are occupied. All choices below can be made deterministically by fixing an order on descriptions.

*Small budgets.* Store a circuit and at most $K$ exceptional addresses reproducing the block exactly, or a failure symbol. At a merge, reconstruct the two children from their descriptions and search for a new such description. Failure cannot discard a global solution with at most $K$ errors. This costs $O(p+n K)$ bits per block.

*Larger gaps.* For a block write $L(h)$ for the loss of $h$ on it, $o=min_h L(h)$, and $d(h,b)$ for the number of disagreements of two circuits on the block. Choose $u=128(n+1)^2 floor(K/g)$ and $r=16(p+1)u^2$. Store a circuit $b$, an integer mass $W$ and a list of $r$ signed addresses $(x_j,sigma_j)$. Estimate loss by
$ Q(h) = d(h,b) + W/r sum_(j=1)^r sigma_j (1-2h(x_j)). $
The second term is a correction to the known distances from $b$. The list may have repetitions. At level $ell$ maintain, simultaneously for all $h$,
$ L(b) <= 2o, quad W <= 8 ell o, quad |Q(h)-L(h)| <= epsilon_ell o. $
At a leaf take the correct constant circuit and zero mass.

*Changing the reference circuit.* At a merge choose $b$ minimizing the sum of the two estimates. The child optima sum to at most the parent optimum. Consequently the new loss is at most $(1+2 epsilon_(ell-1))o <= 2o$. For each child $i$ replace its reference circuit $b_i$ by $b$ using the identity
$ d_i (h,b_i)-d_i (h,b) = sum_(x " in child " i) (b_i (x)-b(x))(1-2h(x)). $
The old lists contribute atoms of weight $W_i/r$. Each address where $b_i$ and $b$ differ contributes a new unit atom of sign $b_i (x)-b(x)$. The combined unsigned mass is
$ W=sum_i (W_i+d_i (b_i,b)) <= (8(ell-1)+4)o, $
since $sum_i d_i (b_i,b) <= sum_i L_i (b_i)+L(b) <=4o$.

*Shortening the list.* If $W=0$ no correction is needed. Otherwise sample $r$ atoms independently in proportion to their unsigned weights. For each $h$ the signed value lies in $[-1,1]$. The probability of an error exceeding $1/u$ in its mean is at most $2 exp(-r/(2u^2))$ by Hoeffding’s inequality. A union bound over $2^p$ circuits is less than one. Fix any successful list. The additional error is at most $W/u$, so $epsilon_ell=epsilon_(ell-1)+8ell/u$ suffices, starting at zero. This proof also covers $o=0$: no positive mass is then introduced.

At the root $epsilon_n <= 1/(32 floor(K/g))$. The minimum estimated loss differs from the optimum by at most this fraction of the optimum. Comparing it to $K+g/2$ separates both promised cases. Each list entry takes $n+1$ bits, and the mass is at most $8n dot 2^n$. Taking the cheaper construction proves the upper bound. The space argument uses the existence of a good list, not a supply of random bits.

= Computation and prior work

Chen, Hirahara, Oliveira, Pich and Santhanam \[3, Definition 6\] allow gaps in both error and circuit size. We keep the size fixed. McKay, Murray and Williams \[4\] merge small circuits representing exact restrictions. The signed correction handles restrictions which need not have small exact circuits. Unlike an additive approximation proportional to the length of the stream \[5\], its error is proportional to the best loss, even when that loss is a vanishing fraction of the length.

*Update time.* The state bound does not charge for evaluating a transition. Exhaustive search can reuse storage for one proposed list and one circuit at a time. Under $"P"="NP"$, one can instead use polynomial time and space in $n,s,K/g$ per update. Here are details of this separate consequence. In the exact branch $K <= (K/g)^2$; existence of a description agreeing with both children can be tested by guessing the description and universally checking an address. In the other branch take $delta=g/(800(n+1)^2(K+g))$, and use $ceil(16(p+1)/delta^2)$ samples. Stockmeyer’s approximate counting theorem \[6\] supplies deterministic relative-$delta$ counts in the polynomial hierarchy: detect zero separately, count a Cartesian power of order $ceil(4/delta)$ within a factor two and take the corresponding root. Rounding down to a multiple of the reciprocal of that order suffices.

Approximate the child distances to choose $b$. Since $d_i (h,b_i)<=L_i (h)+2o_i$, the relative error of the minimized objective is at most $epsilon_(ell-1)+3delta$, still giving $L(b)<=2o$. Keep old masses exact and estimate the new mass, writing $T'$ for the true combined mass and $W$ for its estimate. Then $|W-T'|<=delta T'$ and $W<=8ell o$. For each $h$ estimate positive and negative new contributions separately. Search for a list whose scaled correction differs from this estimate plus the old corrections by at most $4delta W$ for every $h$. Sampling from the true mass proves existence: sampling, mass and counting errors together cost at most $3delta T'$. Any passing list incurs at most $6delta T'$ error. Thus increasing $epsilon$ by $48ell delta$ per level suffices. All weights share a polynomial-bit denominator. Prefix search for the minimizing circuit and a passing list uses the polynomial hierarchy, which collapses under the assumption. There are at most $n$ merges per symbol. This time bound does not assert the same polynomial dependence as the space theorem.

*Formal statement.* `Noise.one_pass_tradeoff` in `Tradeoff.lean` proves both bounds in lexicographic order, for every fixed polynomial degree and all sufficiently large $n$. Its explicit bounds are $T/18874368$ and $10^9 n^(8c) T$ bits. The finite theorem `Noise.headline` also permits any order within each side of the cut. The conditional update-time argument is separate from the formal theorem.

= References

\[1\] M. S. Paterson and I. Wegener. _Nearly optimal hierarchies for network and formula size._ Acta Informatica, 1986. \
\[2\] T. S. Jayram, R. Kumar and D. Sivakumar. _The one-way communication complexity of Hamming distance._ Theory of Computing, 2008. \
\[3\] L. Chen, S. Hirahara, I. C. Oliveira, J. Pich and R. Santhanam. _Beyond natural proofs: hardness magnification and locality._ ITCS, 2020. \
\[4\] D. M. McKay, C. D. Murray and R. R. Williams. _Weak lower bounds on resource-bounded compression imply strong separations of complexity classes._ STOC, 2019. \
\[5\] Z. Karnin and E. Liberty. _Discrepancy, coresets, and sketches in machine learning._ COLT, 2019. \
\[6\] L. Stockmeyer. _On approximation algorithms for \#P._ SIAM Journal on Computing, 1985.
