#set document(title: "When even the cheapest certificate is expensive", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.02in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.55em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let FC = math.op("FC")
#let bs = math.op("bs")
#let OR = math.op("OR")
#let wt = math.op("wt")
#align(center)[#text(size: 19pt, weight: "bold")[When even the cheapest certificate is expensive]

Daniel Berlin#footnote[The separation and gate product bound are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/certificate-floors")[github.com/dberlin/random-agent-research/tree/main/certificate-floors].] \
23 December 2026]

*Abstract.* A total Boolean function can have fractional certificates of cost at most $B$ on every input, yet require $Omega(B^(3/2))$ fixed bits to certify _any_ input. We construct a family with this property. On the same family the maximum certificate cost is quadratic in $B$, and both real degree and deterministic decision-tree depth equal the number of variables. A greedy row construction supplies the entire family without any premise about codes.

= The result

For a total Boolean function $F$, an ordinary certificate at $x$ fixes a set of coordinates to their values in $x$ so that all completions have output $F(x)$. Let $C(x)$ be the minimum size. Write $c_b$ for the minimum of $C(x)$ over inputs of color $b$, and $C$ for its maximum over all inputs. Sensitivity counts single-bit changes that alter the output; $s_b$ takes the maximum at color $b$. Block sensitivity counts the maximum number of disjoint sets of bits that can each be flipped to change the answer. A fractional certificate assigns nonnegative real weights to bits, with weight at least one on the difference set from $x$ to every opposite input. Its cost is the sum of the weights. Write $bs$ and $FC$ for the worst-case block sensitivity and fractional certificate cost, respectively.

*Theorem.* For each integer $j >= 3$ and $k=100j$ there is a total Boolean function on $k^4$ variables with
$ k^3 / 100^2 < c_b <= k^3 quad (b=0,1), quad k^2 j^2 < C <= k^4, $
$ s_0 = s_1 = k^2, quad k^2 <= bs <= FC <= 201^2 k^2, quad deg F = D(F) = k^4. $
Here degree is real multilinear degree, and $D$ is deterministic decision-tree depth. The block and fractional lower bounds have witnesses of each color. In particular $min(c_0,c_1) = Omega(FC^(3/2))$. A separation involving only the _maximum_ ordinary cost would not give this conclusion.

We first build a row with separated accepting words but no short way to certify rejection. A disjunction of rows makes one answer cheap to certify and the other expensive. Composing with its complement forces every outer accepting word to use many expensive inner answers. The Hamming separation, meanwhile, keeps the fractional price low on every rejected row.

= A greedy covering row

Choose a set $P$ of binary words of length $k$ such that:

+ Distinct words have Hamming distance at least $j$.
+ Each word has even weight between $j$ and $k-j$.
+ Every assignment on at most $j$ positions extends to a member of $P$.

Put $V = sum_(i=0)^j binom(k,i)$. Multiplying by $99^(99j)$ and using the binomial expansion of $100^(100j)$ gives $V <= 2^(10j)$, since $100^100 <= 99^99 dot 2^10$. There are at most $V 2^j$ prescriptions to cover. Process them in any order. A prescription leaves at least $2^(k-j-1)$ even completions: reserve one free bit for parity. Exclude closed radius-$j$ balls around all earlier choices and around the all-zero and all-one words. Each ball contains at most $V$ words, so the number excluded is at most
$ (V 2^j + 2) V <= (2^(10j) 2^j + 2) 2^(10j) < 2^(k-j-1). $
Choose a surviving completion. This proves all three properties. The argument does not assert that the row is an affine coset.

= The two levels of composition

Let $g$ test membership in $P$, and $G=OR_k compose g$ on $k$ disjoint rows. Set $F=G compose (not G)$, with a fresh block of $k^2$ bits for each outer bit. For any fixing in a disjoint composition, a child can output one or both values. All combinations of these possibilities are simultaneously realizable. Hence the forced child outputs constitute an outer certificate. Conversely, one can realize any such certificate by independently certifying the specified child values.

*Ordinary costs.* For a false $G$, every row must be forced false and requires more than $j$ pins, by projection. For a true $G$, some row must be forced true. This requires its entire word: changing a free bit would leave $P$ by separation. One complete accepted row suffices. Thus the inner $not G$ costs exactly $k$ at its cheaper color zero and more than $k j$ at color one, where costs here are minima.

At a false $F$, each of $k$ outer rows needs more than $j$ forced positions at cost at least $k$ each. At a true $F$, one row is forced to a word with at least $j$ ones, each costing more than $k j$. Both costs exceed $k j^2$. For the upper bounds, realize an all-zero outer assignment using $k$ pins per child, or certify a full accepted outer row with at most $k^2$ pins per child. These give the two floors at most $k^3$. Finally take an input giving all ones at the outer level. Every outer row rejects, so more than $k j$ positions must be forced, all at price greater than $k j$. This gives the maximum-cost witness.

*Fractional costs.* At a rejected row $x$ at most one accepted word has distance strictly less than $j/2$, by the triangle inequality. Put $2/j$ on each bit and, if that exceptional word exists, add one on any bit where it differs from $x$. Every accepted word is covered at cost at most $201$. For false $G$ pay for all rows; for true $G$ fix one accepted row. Either costs at most $201k$. Complementation preserves fractional certificates. In composition, multiply each inner weight by the fractional weight of its outer position. On any opposite input, the changed children cover at least unit outer weight, and each changed child collects at least its multiplier. The total is at most $201^2 k^2$. Each disjoint sensitive block collects a unit of weight, so no packing exceeds this cost.

*Sensitivity.* A rejected row has at most one pivotal bit because $j>=3$, and one is achievable next to a word. An accepted row has all $k$ bits pivotal. Thus a false $G$ has at most $k$ pivotal bits, attained by placing each row next to a word; a true $G$ has at most $k$, attained with exactly one accepted row. In $F$ a bit is pivotal precisely when its child is pivotal outside and the bit is pivotal inside. Independently maximizing each child of the required color attains $k^2$ at both colors. The singleton blocks give the lower bounds for packing and fractional costs.

*Degree and depth.* On $n$ bits the signed sum $sum_x (-1)^(n-wt(x)) F(x)$ annihilates every monomial omitting a bit and takes value one on the full monomial. For $g$ the sum is nonzero by common parity and nonemptiness. For disjunction the sum is nonzero since only the zero input is rejected. Complementation negates the sum on a nonempty scope. Under disjoint substitution, only the full outer monomial can contribute, and it contributes its coefficient times all full child coefficients. Consequently the full coefficient of $F$ is nonzero. An accepting leaf reached by fewer than $k^4$ queries leaves a coordinate free and has zero signed sum, so a shallower tree cannot compute $F$. Expanding point indicators and querying all bits give the reverse bounds.

= A weighted certificate inequality

Here is a separate bound useful for analyzing heterogeneous gates. Give bit $i$ value-dependent positive prices $w_i(0), w_i(1)$. For any nonconstant total gate the two minimum certificate prices $a_0,a_1$ satisfy
$ a_0 a_1 <= (sum_i sqrt(w_i(0) w_i(1)))^2. $
Choose the cheaper value $x_i$ at every position. Put $b_i=w_i(x_i)$, $g_i=sqrt(w_i(0) w_i(1))$, $W=sum_i g_i$, and $A=a_(F(x))$. Then $0<A<=W$. Fix the coordinates with $W b_i < A g_i$ at their cheap values. The sum of their prices is strictly below $A$ (also for the empty set), so there is a completion $y$ of opposite color. Where $y_i=x_i$ we have $A w_i(y_i)<=W g_i$. Else $W b_i>=A g_i$ and $w_i(y_i)b_i=g_i^2$, giving the same bound. Summing and using the full assignment $y$ proves the inequality. This argument does not require a choice of order for tied ratios.

*Scope.* The separation is an existence result for total functions, not a universal upper bound. It does not settle the optimal exponent for all total functions or prove sharpness within affine membership trees. The Lean statements are `Floors.Matching.separation` and `Floors.gate_product`; the former constructs its row without external hypotheses.
