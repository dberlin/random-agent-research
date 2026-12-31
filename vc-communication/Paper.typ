#set document(title: "Disjointness and inner product cost Θ(n/d) with queries of row VC dimension at most d", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.02in, y: 0.93in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show math.equation.where(block: true): set math.equation(numbering: "(1)")
#show heading.where(level: 1): set text(size: 14pt)
#let disj = math.upright("DISJ")
#let ip = math.upright("IP")
#align(center)[#text(size: 19pt, weight: "bold")[Disjointness and inner product cost $Theta(n/d)$ \ with queries of row VC dimension at most $d$]

Daniel Berlin#footnote[The row covers and signed expansion over adaptive trees are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/vc-communication")[github.com/dberlin/random-agent-research/tree/main/vc-communication].] \
16 December 2026]

*Abstract.* A two-party protocol may adaptively query any Boolean matrix whose rows have VC dimension at most $d$. For $1<=d<=n$, exact nondeterministic disjointness and bounded-error randomized inner product modulo two both cost $Theta(n/d)$, counting certificate bits as well as queries. More precisely, every randomized depth-$m$ protocol has uniform correlation at most $33^m 2^(-n/(8d))$ with inner product. With unbounded VC dimension every finite Boolean matrix reduces to one query by shattering. In the other direction, Göös, Harms and Riazanov proved an $Omega(sqrt(n))$ nondeterministic lower bound for a different problem using equality queries. We allow the entire class of row-VC-$d$ queries and prove the lower bounds by expanding each query as a signed sum of rectangles at successively finer scales.

= Model and results

An equality query compares arbitrary local functions of the two inputs. Its rows are disjoint or identical, so their VC dimension is at most one. Even at dimension one the model here also allows all threshold comparisons: the rows of a threshold matrix are nested. The question is how much a protocol can gain by choosing a different low-dimensional matrix after every reply.

On finite domains $X,Y$, a query $Q$ is a family of sets $Q(x) subset.eq Y$. Its answer is $1$ if $y in Q(x)$ and $0$ otherwise. A set of columns is shattered if all its subsets are traces of rows; the greatest shattered size is the row VC dimension. For each node of a binary tree of depth $m$, the query may be chosen independently, subject only to this dimension bound. In particular we allow arbitrary separate maps of $x,y$ into a larger query matrix: deleting or repeating rows and columns cannot increase the dimension. One party sending a bit is included. We require the bound in the indicated orientation; the transpose of a VC-$d$ matrix need not have dimension $d$.

Write $disj(x,y)=1$ if no coordinate of $x,y in {0,1}^n$ is simultaneously one. Use the sign convention $ip(x,y)=(-1)^(sum_i x_i y_i)$. Certificates of $b$ bits select one of at most $2^b$ trees with Boolean leaves. The union of their accepting sets must be exactly the positive set. Randomness instead selects a tree independently of the input, with output in $\{-1,1\}$.

*Theorem 1.* Put $delta=1/(8d)$ and $k=128d$, for integer $d>=1$.

+ Any exact nondeterministic protocol for disjointness satisfies
  $ 2^b 33^m >= (1+1/k)^(n/2). $
+ Every randomized depth-$m$ protocol for inner product has absolute correlation under the uniform input distribution at most $33^m 2^(-delta n)$. Worst-case error $epsilon < 1/2$ therefore implies $33^m >= (1-2epsilon)2^(delta n)$.

These inequalities give $Omega(n/d)$ for $b+m$ and, at constant error below one half, for $m$ (at least one query is necessary for a nonconstant target at worst-case error below one half). Conversely, query each block of at most $d$ positions separately and combine by conjunction or parity. Such a query has at most $2^d$ rows, so its VC dimension is at most $d$. The upper bound assumes access to the whole class, not to an arbitrary subfamily.

#pagebreak()
= A signed transfer principle

Let $q=1-delta$. For a real matrix $F$ let $F[A,B]$ denote the sum over $A times B$. We work with counting measure, not probability. Suppose for all rectangles
$ abs(F[A,B]) <= L abs(A)^q sqrt(abs(B)). $ <bound>
Write $Q F$ for the entrywise product of $F$ with the query indicator. The asymmetry in @bound lets us spend very little on the number of different row representatives and still exploit small changes in column sets.

*Covering estimate.* On any $A times B$, for $0<eta<=1$, there are at most $(16/eta)^(2d)$ actual rows to which every row can be mapped within $eta abs(B)$ disagreements on $B$. This also follows from the stronger packing estimate of Haussler \[1\]. Here is a direct derivation. Take a maximal separated family, with pairwise distances strictly greater than $eta abs(B)$. For size $M>=2$ sample $ell=d+ceil(3 ln M/eta)$ independent uniform columns of $B$. The probability that some pair is not separated by the sample is at most $M^2 exp(-eta ell)<1$. By the Sauer–Shelah bound \[2\], $M <= sum_(i=0)^d binom(ell,i) <= (e ell/d)^d$; the last inequality follows by weighting the binomial expansion by $(d/ell)^i$. Thus $R=M^(1/d)$ satisfies $R<=e(2+3 ln R/eta)<=5 e sqrt(R)/eta$, giving the estimate. Empty sets and $M<=1$ are immediate. Maximality gives coverage.

*Lemma 2.* If @bound holds, then $Q F$ satisfies it with constant $16 L$ for every allowed $Q$.

*Proof.* On a given rectangle coarsen the row labels from fine to coarse. At level $j>=0$ put $u=2^j$, $D=8d$, $K=256^(2d)$. The covering estimate at radius $(2u)^(-4)$ gives at most $K u^D$ representatives. Start from exact row labels at an arbitrary finite level $J$ with $abs(A)<=K 2^(J D)$. For $j=J,...,1$, send each current representative to one representative at level $j-1$ with disagreement at most $abs(B)/u^4$. The new representatives are still original rows, so the same cover applies again. At level zero send all labels to the empty set. This also respects the disagreement bound at $u=1$.

For a current row label $r$, the rows mapped to it form a set $A_r$. The change of mask on these rows is the difference of two rectangles: use the two directed differences between $r$ and its parent, intersected with $B$. The sum of absolute correlation bounds for this level is at most
$ 2 L sqrt(abs(B))/u^2 sum_r abs(A_r)^q
 <= 2 L abs(A)^q sqrt(abs(B)) K^delta / u . $
Indeed the row fibers partition $A$, concavity bounds the sum by $abs(A)^q (K u^D)^delta$, and $D delta=1$. Summing the geometric series costs at most $4K^delta L=16L$. The expansion is exact and signed: no approximate test is ever substituted into a branch of the protocol. #h(1fr) $square$

#pagebreak()
*Lemma 3.* If $T$ is a depth-$m$ tree with leaf payoffs in $[-1,1]$, then $F T$ satisfies @bound with constant $33^m L$.

*Proof.* This holds for constant leaves. Write $T=T_0+Q T_1-Q T_0$, where $T_i$ are the subtrees. Apply the induction hypothesis and Lemma 2 twice. The multiplier is $1+2 dot 16$. No assumption that a transcript is itself a rectangle is needed. #h(1fr) $square$

= Inner product

For $N=2^n$ the sign matrix $H$ of inner product has orthogonal rows of squared length $N$: a coordinate on which two rows differ cancels their scalar product. Consequently
$ abs(H[A,B])^2 <= abs(B) sum_y (sum_(x in A) H(x,y))^2 = abs(A) abs(B) N . $
Since $q>=1/2$, this implies @bound with $L=sqrt(N)$. Lemma 3 on the full rectangle gives $33^m N^(1+q)$ for the unnormalized correlation, proving the second assertion after division by $N^2$ and averaging over the coins.

= The asymmetric disjointness witness

Replace each column bit by a symbol from an alphabet with $k$ ordinary symbols (all interpreted as zero) and one special symbol (interpreted as one). Pulling back the protocol just repeats columns. A signed tile has both entries equal to one in each ordinary column and entries $2,-2$ in the special column, in row order $0,1$. Write $F_n$ for the product of $n$ tiles. Erasing the negative entry in each tile before taking the product gives $G_n$. Then $G_n$ vanishes on intersecting pairs, agrees with $F_n$ on disjoint pairs, and has total mass $(2(k+1))^n$. In particular $G_n$ is not the positive part of $F_n$: intersections of even size can have positive sign.

*Lemma 4 (two-point estimate).* For $a,b>=0$, $0<delta<=1/2$, $k>=4$, and $k delta>=16$, set
$ P(s,t)=k(s+t)^2 + 4(s-t)^2 . $
Then $P(a^q,b^q) <= k 2^(2delta) (a+b)^(2q)$.

*Proof.* By homogeneity assume $a+b=2$, the zero case being trivial. Write $u=sqrt(a)$, $v=sqrt(b)$, $g=2-u-v>=0$. By weighted AM–GM,
$ a^q <= s=(1-2delta)a+2delta u, quad b^q <= t=(1-2delta)b+2delta v. $
The polynomial $P$ has nonnegative coefficients. Now $s+t=2-2delta g$ is in $[0,2]$, so $(s+t)^2 <= 4-4delta g$. Also
$ (s-t)^2 = (u-v)^2 ((1-2delta)(u+v)+2delta)^2 <= 4(u-v)^2 <= 16g, $
since $(u-v)^2=4-(u+v)^2$. Thus $P(s,t)<=4k+(64-4k delta)g<=4k$. #h(1fr) $square$

#pagebreak()
*Lemma 5 (energy).* For every set of rows $A$,
$ sum_y (sum_(x in A) F_n(x,y))^2 <= (k 2^(2delta))^n abs(A)^(2q). $
*Proof.* At length zero the only sets have size zero or one. Split $A$ according to the first bit into slices of sizes $a,b$. Write $f,g$ for their two row sums as functions of the remaining column symbols. The new energy is $sum_y P(f(y),g(y))$, since the special column contributes the square of twice the difference. Cauchy–Schwarz and $k>=4$ bound this by $P(norm(f)_2,norm(g)_2)$: the coefficient of the cross term is $2(k-4)>=0$. Apply induction, monotonicity on the nonnegative quadrant, and Lemma 4. #h(1fr) $square$

Cauchy–Schwarz on $B$ now gives @bound for $F_n$ with $L=(sqrt(k) 2^delta)^n$. For any fixed certificate its acceptance indicator $T$ is zero off disjoint pairs. Hence the mass it accepts under $G_n$ equals the correlation with $F_n$. By Lemma 3 this is at most
$ 33^m (sqrt(k) 2^delta)^n (2^n)^q sqrt((k+1)^n) = 33^m (2 sqrt(k(k+1)))^n . $
Sum over all certificates. Overlap is harmless because $G_n$ is nonnegative. Comparing with its total mass proves Theorem 1. In particular the proof gives exponentially small coverage for every sound protocol below the threshold. Two-sided error for disjointness is not covered: even a small set of false positives may carry substantial signed weight.

= Consequences and context

If arbitrarily large VC dimension is available, any finite Boolean matrix reduces to one query with unrestricted local maps. Shatter as many columns as the target has, then choose a realizing row for each target row. This direction is known \[3\]. Theorem 1 supplies a quantitative converse. For example, a relation omitting a fixed complete bipartite graph $K_(s,s)$ cannot shatter $s+ceil(log_2 s)$ columns: at least $s$ rows would contain the same first $s$ columns. Thus the bounds apply in particular to equality and weakly sparse queries.

The proof builds on unsigned rectangle area in oracle protocols \[4\], product-distribution approximation by row representatives \[5\], and geometric chaining \[6\]. The dimension bound concerns the query matrices; the inputs to disjointness still range over the entire Boolean cube. The signed expansion is exact, so its cost per query is independent of the protocol depth. Göös, Harms and Riazanov \[7\] use fractional decompositions for equality queries and give a constant-cost randomized communication problem requiring $Omega(sqrt(n))$ nondeterministic equality queries.

#pagebreak()
= Formalization

`Packing.lean` derives the row covers from VC dimension. `Area.lean` and `Transfer.lean` prove the signed expansion and its iteration over adaptive trees. `Witness.lean`, `Binary.lean` and `Disjoint.lean` establish orthogonality, the two-point inequality and the product energy estimate. `VCCommunication.lean` applies these bounds to the two problems. In `Protocols.lean`, `VC.randomized_inner_product` bounds unnormalized correlation for finite probability mixtures and `VC.vc_disjointness` proves the unnormalized covering inequality on the original Boolean inputs for an arbitrary finite set of certificates.

= References

\[1\] D. Haussler. Sphere packing numbers for subsets of the Boolean n-cube with bounded Vapnik–Chervonenkis dimension. _J. Combin. Theory A_ 69 (1995), 217–232. #link("https://doi.org/10.1016/0097-3165(95)90052-7")[DOI].

\[2\] N. Sauer. On the density of families of sets. _J. Combin. Theory A_ 13 (1972), 145–147. #link("https://doi.org/10.1016/0097-3165(72)90019-2")[DOI].

\[3\] Y. Fang, L. Hambardzumyan, N. Harms, P. Hatami. _No Complete Problem for Constant-Cost Randomized Communication_, Remark 3.4. #link("https://eccc.weizmann.ac.il/report/2024/064/")[ECCC TR24-064].

\[4\] A. Chattopadhyay, S. Lovett, M. Vinyals. Equality alone does not simulate randomness. _CCC_ (2019), 14. #link("https://doi.org/10.4230/LIPIcs.CCC.2019.14")[DOI].

\[5\] R. C. Bottesch, D. Gavinsky, H. Klauck. Correlation in hard distributions in communication complexity. _APPROX/RANDOM_ (2015), 544–572. #link("https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.544")[DOI].

\[6\] E. Ezra. A size-sensitive discrepancy bound for set systems of bounded primal shatter dimension, §3. #link("https://arxiv.org/abs/1307.8139")[arXiv:1307.8139].

\[7\] M. Göös, N. Harms, A. Riazanov. Equality is far weaker than constant-cost communication. #link("https://arxiv.org/abs/2507.11162")[arXiv:2507.11162].
