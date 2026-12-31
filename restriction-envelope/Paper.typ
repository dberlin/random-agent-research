#set document(title: "Selecting a low-correlation restriction without summing over all label sets", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let lg = math.op("log")
#let ex = math.bb("E")
#let tc = math.op("TC")
#let endproof = h(1fr) + $square$
#align(center)[#text(size: 18pt, weight: "bold")[Selecting a low-correlation restriction \ without summing over all label sets]

Daniel Berlin#footnote[The encoding and compression bounds for Theorem 6 are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/restriction-envelope")[github.com/dberlin/random-agent-research/tree/main/restriction-envelope].]]

*Abstract.* Suppose the normalized residual entropy of some tuple of labels is at least $lambda$ after a random restriction. For $0<delta<=1$, among the next $O(delta^(-1) lg(1/lambda)+1)$ doublings of the retention probability, if available, we can choose a maximizing tuple whose conditional total correlation is at most $delta$ times its residual entropy. The bound is independent of the number of tuples. For $r$ labels of total normalized cost $U$, a binary tree supplies a tuple omitting $O(U)$ labels in $2^(O(U^2 lg^2(2r)))$ scales, in place of the $O(2^r/tau)$ scales used to force absolute normalized correlation below $tau$ for every subset. We give an example of width-bounded decision lists for which the absolute normalized correlation is at least $c/J$ throughout $J$ scales for an absolute $c>0$.

= Entropy at consecutive scales

Let $X$ be any random word on $m$ Boolean coordinates. The labels $L_1,...,L_r$ are fixed functions of $X$ with finite ranges. Write $L_I$ for the tuple indexed by $I$. Retain each coordinate independently with probability $p$, independently of $X$. Let $F$ be the retained set, $Z=(F,X_(overline(F)))$ the restriction, and $n_p=p m$. Use binary entropy, averaged over the conditioning variables. Put
$ g_I(p)=H(X_F | Z,L_I), quad f_I(p)=g_I(p)/n_p, quad t_I(p)=tc(X_F | Z,L_I)/n_p. $
Total correlation is the sum of the individual conditional entropies minus the joint conditional entropy, computed within each restriction and label class and then averaged. Thus $0<=f_I<=1$ and $t_I>=0$.

The restriction argument for Boolean branching programs in [1, Lemma 2] averages over all $2^r$ choices of $I$. This is useful when every tuple will be needed, but the rectangle argument in [1, Lemma 4] needs near-independence for just one complement of a small set. The choice of complement may depend on the retention probability. We first isolate that choice from the question of how much entropy remains. Differentiation with respect to an erasure probability also underlies the area theorem in coding theory [2].

*Lemma 1.* For $0<p<=1/2$,
$ 0<=t_I(p)=g'_I(p)/m-f_I(p) <= 2(f_I(2p)-f_I(p)). $
In particular $f_I$ is nondecreasing throughout $(0,1]$.

*Proof.* Regard $g_I$ as a multilinear polynomial in separate retention probabilities. Its partial derivative in coordinate $j$ is the average gain in joint entropy when $j$ is added to the live set. By the chain rule the gain is the entropy of $X_j$ given the frozen coordinates other than $j$ and the labels. Averaged over their values, this can only increase as the frozen set shrinks. Coupling the live sets shows that the diagonal derivative is nondecreasing. Multiplying that derivative by $p$ gives the expected sum of live marginal entropies, proving the identity and monotonicity. Convexity gives $p g'_I(p)<=g_I(2p)-g_I(p)$. Divide by $p m$ and subtract $f_I(p)$. #endproof

*Theorem 2 (envelope).* Let $cal(C)$ be any nonempty collection of label subsets and $f(p)=max_(I in cal(C)) f_I(p)$. Suppose $f(u)>=lambda>0$, $delta>0$, $2^N u<=1$, and $lambda(1+delta/2)^N>1$. Some $p=2^i u$, $0<=i<N$, and a maximizing $W$ satisfy
$ f_W(p)>=lambda, quad t_W(p)<=delta f_W(p). $

*Proof.* At every unsuccessful step, take a maximizer $W$ at the left endpoint. By Lemma 1,
$ f(2p)>=f_W(2p)>f(p)(1+delta/2). $
Failure at every step would give $f(2^N u)>1$. The proof works for any rule for breaking ties. For $0<delta<=1$, one may take
$ N=floor(4 ln(1/lambda)/delta)+1, $
since $ln(1+delta/2)>=delta/4$. #endproof

There is a simultaneous version with a different dependence on the family. For any nonnegative weights $c_I$, sum Lemma 1 over $N>=1$ steps and then over the labels. At some $i<N$,
$ N sum_I c_I t_I(2^i u) <= 2 sum_I c_I (1-f_I(u)) <= 2 sum_I c_I. $
In particular, for at most $2^H$ tuples and $2^(12H-1)$ steps, the unweighted sum of the normalized correlations at a single rate is at most $4 dot 2^(-11H)$.

= Finding a complement with positive entropy

Assume $r>=2$, put $h=ceil(lg r)$ and let $d=m-H(X)$. On the dyadic scales $p=2^i u<=1$ in use suppose
$ (r d + sum_(j=1)^r H(L_j | Z))/n_p <= U, quad U>=1. $ <budget>
This hypothesis bounds the information in the labels under restrictions, not their alphabet sizes. Set $kappa=1-h_2(1/4)$, where $h_2$ is the binary entropy function, and write
$ D=ceil(8U/kappa), quad R=ceil(8(h+1)U/kappa), quad G=R+1, quad eta=2^(-2R-4), $
$ A=8G lg(3e/eta), quad gamma=2^(-A), quad lambda=A gamma eta/2. $
The constant $e$ is the base of natural logarithms. The case of interest is $D<r$.

*Theorem 3.* Take positive integers $B,N$ with
$ B>6(h+1)U/(A gamma eta), quad lambda(1+delta/2)^N>1, quad 2^(B+N)u<=1. $
Under the displayed budget, there is a scale $p=2^i u$, $B<=i<B+N$, and a tuple $W$ omitting at most $D$ labels, satisfying Theorem 2. For $delta=1/(2^20 lg(e/lambda))$ the required number of doublings is at most $2^(O(U^2 lg^2(2r)))$.

*Proof.* If $D>=r$, we can omit all labels. At $2^B u$ the normalized residual entropy without labels is at least $1-2^(-B) U/r>1/2>lambda$, by the chain rule and the budget at $u$. Apply Theorem 2 to the collection consisting of the empty tuple.

Suppose $D<r$. Place the labels at the leaves of a complete binary tree of height $h$, padding with empty leaves. Use only nodes containing a label. For a live coordinate and a node $I$, say the node owns the coordinate if the smaller conditional bit probability given $Z,L_I$ is at most $1/4$. The expected number of owned coordinates at this node is at most
$ (d+H(L_I | Z))/kappa. $
Indeed their marginal entropy deficits are at least $kappa$ each. The sum of marginal deficits is bounded by the joint deficit; before the labels are given the mean deficit is at most $d$ by the chain rule. At each depth the nonempty nodes partition the labels, so the sum of the bounds is at most $U n_p/kappa$.

Draw a restriction and an input, weighting them by $abs(F)/n_p$, and then a uniform live coordinate. With probability at least $3/4$ there are at most $D$ leaf owners and at most $R$ owners in total. Starting at the root, open an internal node exactly if it is an owner. Each unopened nonowner becomes a white piece. Each reached owning leaf is red. The resulting partition has at most $G$ white pieces and $D$ red leaves. To count choices, encode every red leaf by one extra binary split and make empty nodes terminal. The shape is an ordered full binary tree with at most $R$ internal nodes; the original height identifies the extra splits. There are fewer than $2^(2R+1)$ such shapes by the Catalan bound. One fixed partition thus has mass at least $eta$ at this scale.

Let $W$ be its white union. Given $Z,L_W$, let $J$ be all live coordinates whose minority probabilities exceed $1/4$ in *every* white piece. Write $alpha=ex abs(J)/n_p>=eta$. Flip bits in $J$ independently with probability $gamma$ to produce $Y$ from $X_F$. By the chain rule applied to the error vector, subadditivity, and concavity for the $n_p$ expected live coordinates,
$ H(X_F|Z)-H(Y|Z)<= n_p (h_2(gamma alpha)-alpha h_2(gamma))<=n_p gamma alpha lg(e/alpha). $
In detail, the conditional entropy of the error given the input and restriction is $alpha n_p h_2(gamma)$. Its entropy given the restriction is at most $n_p h_2(gamma alpha)$ by Jensen with the same size weighting as above.

For each white piece $I$ let $Delta_I=H(Y|Z,L_I)-g_I(p)$. The change of a bit probability is at most $gamma$ times its conditional probability of belonging to $J$. If this probability is positive the initial marginal lies in $[1/4,3/4]$. The entropy tangent has absolute slope at most $lg 3$ there. Hence
$ Delta_I <= n_p t_I(p)+gamma alpha n_p lg 3. $
The labels are functions of the input and restriction. Expanding $H(L_I|Y,Z)$ by the chain rule and using subadditivity across the white pieces gives
$ Delta_W/n_p <= Psi(p)+G gamma alpha lg(3e/eta), quad Psi(p)=sum_(I " a nonempty tree node") t_I(p). $
On the other hand $H(Y|Z,L_W)>=H(Y|X_F,Z)=alpha n_p h_2(gamma)$. Consequently
$ f_W(p)>=(7/8) A gamma alpha-Psi(p). $

Let $f$ be the envelope over all complements of at most $D$ labels. At every scale with $f(p)<lambda$ we have $Psi(p)>=(3/8)A gamma eta$. By Lemma 1, each node contributes at most $2(1-f_I(u))$ to the sum over the first $B$ steps. Summing by depth at $u$ bounds the total by $2(h+1)U$. The choice of $B$ therefore guarantees $f(2^B u)>=lambda$. Apply Theorem 2 starting at that point. Finally $A=O(U^2 lg^2(2r))$ and $N=O(lg^2(e/lambda))$ suffices at the indicated tolerance. #endproof

= From relative correlation to many completions

We explain why an error proportional to residual entropy is enough for the mask argument. Write $f=f_W(p)$, $L=lg(e/lambda)$, $beta=f/(4L)$ and assume $t_W(p)<=f/(2^20 L)$. In a cell of $(Z,L_W)$ write $b_j$ for the live minority probabilities and $s=sum_j b_j$. By concavity,
$ f<=h_2(ex s/n_p), quad ex s>=beta n_p. $
For the second assertion, $h_2(beta)<=beta lg(e/beta)<f$ since $lg(e/f)<=L$ and $lg(4L)<3L$ for $L>=lg e$.

*Proposition 4.* Fix the parameters above and let $n_p$ tend to infinity. Designate any subset of inputs as good, possibly depending on the restriction, with failure probability $o(1)$. A positive fraction of the joint input and restriction law admits a set of $a>=beta n_p/4$ live positions such that fixing their exterior leaves at least $2^(a-a/1024)$ good strings in the same cell. Every selected coordinate has positive minority probability in the cell.

*Proof.* Ignore cells with $s<beta n_p/2$. On each remaining cell let $P$ be its actual law and $Q$ the product of its marginals. Independently for each bit in the product law, choose a fair draw with probability $2b_j$ and otherwise output the majority bit. Let $a$ be the largest power of two at most $s$. The expected number of fair positions is $2s$. If possible keep the first $a$. Given the full mask and the exterior, the retained bits are uniform under $Q$.

Define failure to be a shortage of positions or sampling a good cell member with too few good completions. Under $Q$ its probability is at most $exp(-s/4)+2^(-a/1024)$, hence at most $2^(-s/4096)$ for large $s$. Use the same posterior mask law given the string under $P$. The divergence of the two joint laws equals the cell total correlation. Applying binary relative entropy to the failure event yields
$ s Pr_P("failure") <= 4096 (1+tc_"cell"). $
Its average on retained cells is at most $4096+beta n_p/64$. Discarding small cells lost at most $beta n_p/2$ of the original expected weight. The atypical event $abs(F)>2 n_p$ has weight $o(n_p)$ by the binomial second moment and a tail bound. On the remaining cells $s<=n_p$, so bad inputs cost $o(n_p)$ and a positive fraction survives. #endproof

For the path labels in [1], every coordinate in the chosen mask is untouched by the white paths. The compulsory scan then puts every such coordinate in a red segment. Thus if the good red paths use at most $epsilon abs(F)$ live coordinates, $a<=epsilon abs(F)$. This upper bound is essential when choosing a second set of size $ceil(2^14 a lg(e abs(F)/a))$. For fixed parameters and sufficiently small $epsilon$ this is at most $abs(F)/8$. The other loss in [1, §4] is controlled by $epsilon lg(e abs(F)/a)=O(epsilon A)$ on typical restrictions. For $U=O(K+1)$ and $epsilon=O(K^2/r)$ it can be made arbitrarily small by taking $r$ a sufficiently large multiple of $(K+1)^4 lg^2(2K+2)$.

= An obstruction for absolute correlation

*Proposition 5.* For positive integers $J,m$ with $J 2^J$ dividing $m$, there is a decision list on a uniform word such that $t(p)>=1/(36J)$ simultaneously for $2^(-J)<=p<=1$.

*Proof.* Use $J$ layers of equal size with disjoint blocks of lengths $2^j$, $1<=j<=J$, in layer $j$. Within a block list each odd-parity assignment as a separate term, followed by an empty default. Output the vector of first-hit indices. This is one decision list: take conjunctions of block terms in lexicographic order of their index tuples. Its width is at most $m$. Splitting into $r$ disjoint copies when $r J 2^J$ divides $m$ gives width $m/r$ per list with the same lower bound for the tuple.

A default leaves uniform even parity. When at least two coordinates remain live the block then contributes one bit of total correlation, since each live marginal is fair and exactly one parity equation remains. Choose $j$ with $1<=p 2^j<=2$. The probability that each half has a live coordinate is at least $(1-exp(-1/2))^2>=1/9$, independent of the default event of probability $1/2$. There are $m/(J 2^j)$ blocks at that scale. Summing their contributions and dividing by $p m$ gives $t(p)>=1/(18J p 2^j)>=1/(36J)$. #endproof

The lower bound concerns absolute total correlation. In the even-parity example the individual uncertain bits are already fair, so the change of their marginal entropies under symmetric noise is zero.

= First-hit entropy by complementary projections

The label cost in the budget can be estimated directly for bounded-width decision lists. Fix an ordered list of conjunctions on $m$ bits, each using at most $w$ distinct positions. Every input satisfies a term. Let $J(x)$ be the first such index and $p_j$ its probability under the uniform law. Lovett, Wu and Zhang [3] use a random restriction and hypercontractivity to bound the number of terms needed at a prescribed error. At retention probability $1/2$ their useful-index and noise estimates give $sum_j p_j^(2/3)<=8^w$. For the entropy estimate we can instead pair each restriction with its complement.

*Theorem 6.* We have
$ sum_j sqrt(p_j) <= 3^w, quad H(J(X)) <= m-H(X)+2w lg 3 $
for every law of $X$ in the entropy inequality. At most $2^(6w)$ indices carry all but $2^(-w)$ of the uniform mass.

*Proof.* Call $j$ useful if an extension of the restriction has first hit $j$. Represent a restriction by two bits per position: a fixed flag and a value, unused if the flag is zero. For each useful $j$, freeze the live positions of its term to the prescribed values. The resulting restriction identifies $j$ as the first fully satisfied term: a witnessing extension still extends the new restriction, so no earlier term can be forced true. On each of the at most $w$ positions in the term, record one of three symbols: unchanged, frozen from a live zero, or frozen from a live one. The restriction and these symbols recover the original pair. Thus the expected number of useful indices is at most $3^w$.

Write $A_j={x:J(x)=j}$ and let $q_j(S)$ be the fraction of assignments on $S$ extending to $A_j$. The projections on $S$ and its complement together identify every word. Hence
$ p_j <= q_j(S) q_j(overline(S)), quad
  sqrt(p_j) <= (q_j(S)+q_j(overline(S)))/2. $
For a uniform set $S$, the two terms have equal expectations. Their common expectation is the probability that $j$ is useful. Sum over $j$. Indices with $p_j<2^(-6w)$ have total mass at most $2^(-3w) sum_j sqrt(p_j) <= 2^(-w)$.

For the entropy inequality give label $j$ code weight $q_j=sqrt(p_j)/3^w$, and word $x in A_j$ weight $v_x=q_j/abs(A_j)$. Both systems have total weight at most one. The product $q_(J(x))v_x=2^(-m) 3^(-2w)$ is independent of $x$. Gibbs' inequality applied to both systems gives $H(J(X))+H(X)<=m+2w lg 3$. #endproof

For a segment label $L$ that differs from the truncated index $J$ with probability $epsilon$ under $X$, one obtains
$ H(L(X))<=m-H(X)+2w lg 3+1+epsilon m. $
Indeed, on an agreement encode the index using the law of $J(X)$; on a disagreement encode the whole word. More precisely, take the mean of the law of $J(X)$ and the law of $L$ on a uniform word as the code distribution. The factor of two costs one bit. At a disagreement the second law gives the realized label mass at least $2^(-m)$. This applies even if the width cutoff removes arbitrarily many terms.

= Formal proofs

`EntropyEnvelope.lean` proves Theorem 2 (`entropy_envelope_exact`) and its explicit logarithmic bound (`entropy_envelope`) for an arbitrary finite probability space, Boolean word and finite family of labels. `BooleanEntropy.lean` derives the conditional entropy identities from fibre masses. `Erasure.lean` proves the dyadic inequality by coupling two independent-coordinate restrictions at different rates, without differentiation. `ScaleBound.lean` gives the scale count. The simultaneous estimate is `common_rate`, with the specialization `growing_common_rate`.

`TreeComplement.lean` proves Theorem 3 from the conditional entropy budget (`tree_complement`), including the bound on the number of scales with one absolute constant (`tree_asymptotic`). The proof constructs the tree and selects its white pieces, bounds the entropy change under independent flips, and sums the correlation charges over the levels. Only the first $B$ scales need the budget assumption.

`ListObstruction.lean` proves Proposition 5 for every real retention probability in the stated interval (`list_obstruction`), including the version with disjoint lists of width $m/r$ (`split_list_obstruction`).

For Theorem 6, `Useful.lean` proves the encoding bound, `ProjectionBound.lean` proves the square-root and compression estimates, and `ListEntropy.lean` proves the entropy inequality for arbitrary input laws. In `PathEntropy.lean`, `selected_width` charges only the probability that the selected term exceeds the cutoff, without any bound on the widths of the other terms.

= References

1. _Exponential size for linear-time nondeterministic Boolean branching programs testing primality._ Lemmas 2–4.
2. C. Méasson, A. Montanari, T. Richardson and R. Urbanke. #link("https://arxiv.org/abs/cs/0410028")[Life above threshold: from list decoding to area theorem and MSE.] 2004.
3. S. Lovett, K. Wu and J. Zhang. #link("https://arxiv.org/abs/1909.10658")[Decision list compression by mild random restrictions.] Sections 2.2–2.4.
