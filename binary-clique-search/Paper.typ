#set document(title: "Communication for binary clique search in blocks", author: "Daniel Berlin")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let EE = $bb(E)$
#let prob = math.op("Pr")
#let KL = math.op("KL")
#align(center)[#text(size: 16pt, weight: "bold")[Communication for binary clique search in blocks]

Daniel Berlin]

*Abstract.* Two players each know half the address of one vertex in every block of a public graph. They must find a missing edge among these vertices. For independent missing edges of probability $q$, we prove a tight public-coin bound of $Theta(q^(-1\/2) log N)$ bits when the half-address alphabet has size $N$, the expected number $q N$ of missing edges on a line is polynomially large, and the number of blocks is polynomially bounded and sufficiently large. The upper bound samples two groups of blocks. For the lower bound we synchronize the coordinates exposed by the two players and use a level-two inequality to control correlations among the remaining coordinates. We also give a counterexample to a published one-sided sparsity criterion and a quantitative replacement under two-sided sparsity.#footnote[The counterexample to the one-sided statement for powers of two is formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/binary-clique-search")[github.com/dberlin/random-agent-research/tree/main/binary-clique-search].]

= The block problem

Let $N>=2$ be a power of two. Each of $k>=2$ blocks contains $n=N^2$ vertices. Alice has $x in [N]^k$, Bob has $y in [N]^k$, and the selected vertex of block $i$ is $v_i=(i,x_i,y_i)$. Only edges between distinct blocks matter. The output is a *full missing edge*: two selected vertices $v_i,v_j$ with $i!=j$ and $v_i v_j in.not E(G)$. In the weaker *pair* problem it suffices to name $i,j$ with this property. This is the block setting of de Rezende et al. \[DEGJR, §§2.3–2.4, 6\]. Our $N$ denotes the size of their alphabet $Sigma$, not the total number $k n$ of vertices.

The graph is known before the protocol is chosen. Public coins select a binary protocol tree with fixed output labels at its leaves. Individual trees may err; cost is maximum depth over all coin choices. *Uniform success* averages over independent uniform $x,y$ and the coins. An input with no witness counts as failure. We write $R_sigma(G)$ for the minimum cost of achieving success at least $sigma$ on every input, with full labels. Logs are binary except for $ln$.

*Theorem 1 (random graphs).* Fix $0<sigma<1$, $0<epsilon<=1$. Let $N -> infinity$, $k<=N^(O(1))$, and let each cross-block edge be missing independently with probability $q$ where
$ q N >= N^epsilon, quad k q >= 2048 ln n. $
With probability $1-o(1)$ the problem is total and
$ R_sigma(G)=Theta_(sigma,epsilon)(q^(-1\/2) log N). $
The lower bound holds already for uniform success at least $sigma$, without the assumption on $k q$. If $q=o(1)$, the same asymptotic cost and uniform lower bound hold for pair output.

The restriction for pair output matters: for $q=1$ any fixed pair works. The lower bound for small $q$ will not use the cost of writing out the two vertices.

*Numerical consequence.* For $k=n$ and $p=1-q=1-n^(-1\/3)$, we have $q N=N^(1\/3)$. Thus the cost with high probability is $Theta(n^(1\/6) log n)$. In particular the $Omega(n^0.22)$ example following \[DEGJR, Theorem 6.1\] is false for the block problem. In that theorem the first term of the minimum is $(n^0.05 q)^(-1\/2)=n^(17\/120)$, smaller than the second term $n^0.225/log(k n)$. Our upper bound contradicts the example, not the stated lower bound of Theorem 6.1.

*Why a square root?* Exchanging the addresses at $m$ public positions costs $2m log N$ bits but tests $binom(m,2)$ pairs. For a fixed input chosen before the graph, one expects a witness once $q m^2$ is of constant order. We must show this works even for inputs chosen after seeing the graph, and that an arbitrary interactive protocol cannot do much better by selecting its pairs adaptively.

= Which lines must be sparse?

Fix distinct blocks $i,j$. Regard the indicator of $v_i v_j in.not E(G)$ as a four-dimensional array indexed by $x_i,y_i,x_j,y_j$. A *line* varies just one symbol while fixing the other three. Call the graph *two-sided $s$-sparse* in missing edges if every line contains at most $s$ ones, for every pair of blocks.

*Counterexample to \[DEGJR, Theorem 6.2\].* Definition 3.1 there bounds lines varying $y_j$ for all ordered $i!=j$. Reversing the blocks allows $y_i$ to vary but does not interchange the players. Take $k=N+1$, no edges within blocks, and set
$ v_i v_j in.not E(G) quad <==> quad y_i=y_j quad (i!=j). $
Every required line has exactly one missing edge, so the printed hypothesis holds with $s=1$. Every input has a witness. Bob takes the lexicographically first pair $i<j$ with equal symbols and sends the indices and their common symbol. Alice sends $x_i,x_j$. Each transcript specifies a full missing edge. This costs at most $2 ceil(log k)+3 log N$ bits deterministically, whereas Theorem 6.2 asserts $Omega(sqrt(n^0.45/s))=Omega(N^0.45)$ here. The omitted lines can have all $N$ entries missing.

*Theorem 2 (two-sided sparsity).* For a two-sided $s$-sparse graph, the uniform success $rho$ of any depth-$d$ protocol, even for pair output, satisfies, with $a=1+sqrt(2)$,
$ rho <= (16s)/N (1+binom(d,2)+a d+a^2) <= (112 s)/N (d+1)^2. $
In particular, constant success requires $Omega(sqrt(N/s))$ bits as $N/s -> infinity$ for $s>0$. There is no exponent loss in the alphabet size. For full labels one also has $rho<=2^d/N^4$: each fixed missing edge requires four specific symbols and there are at most $2^d$ leaves after fixing the coins.

*Relation to earlier work.* For missing edges given by equality of both halves, the pair problem is the split collision problem. The $Omega(n^(1\/4))$ scale for this case is due to Yang and Zhang \[YZ\]. Their argument already uses density restoration on whole symbols and charges newly available collisions. Göös et al. \[GGJL, §5\] use subcube-like protocols and first dangerous nodes; Riazanov et al. \[RSSY, §3.3, Lemma 17\] obtain exponential codimension tails via entropy deficiency. The proof in \[DEGJR, §6\] also separates uncovered outputs from pairs discovered during the protocol.

Theorem 2 uses these ideas with one constant factor for both singles and pairs and a direct second-moment bound on the number of marks. Theorem 1 charges $Theta(log N)$ bits per exposed block. This allows a polynomial distortion in the remaining probabilities, which a line bound alone would pass on to the success estimate.

= Restoring one or two symbols

Fix the coins. Refine the tree for analysis, without charging auxiliary splits as communication or changing any output. Each history is a rectangle $X times Y$; conditioned on it the two sides are independent and uniform on their respective sets. On each side mark some coordinates, initially none. Marked symbols are constant throughout the side set. Unmarked symbols need not be nonconstant. If $m$ coordinates on side $X$ are unmarked, put
$ D_X=log(N^m/abs(X)). $
Projection onto these coordinates is injective, so $D_X>=0$; define $D_Y$ similarly.

A side is *restored* at threshold $T$ if each atom on any $t=1,2$ unmarked coordinates has mass at most $T/N^t$. Test the first violating atom in a fixed order determined by the history alone. Mark its $t$ coordinates on the yes child. Recurse on both nonempty children. Each proper split shrinks the set and each certain yes adds marks, so this terminates.

*Proof of Theorem 2.* Use $T=16$. After each actual bit restore the speaker, including at the last bit. The other side remains restored. Let $R$ count marks on the two sides with multiplicity, $U$ be their union, and $b$ the number of actual bits so far. The process
$ W=2^((D_X+D_Y+R-b)\/2) $
is a nonnegative supermartingale starting at one. Indeed a branch of conditional mass $p$ increases the relevant deficiency by $log(1/p)$ less $log N$ per new mark. At a real bit the conditional expected multiplier is $(sqrt(p)+sqrt(1-p))/sqrt(2)<=1$. For a restoration split with yes probability $p>16/N^t$ it is
$ sqrt(1-p)+sqrt(p 2^t/N^t) <= sqrt(1-p)+p/2 <= 1, $
since $2^t<=4$. Null branches contribute zero. Consequently at the refined leaf
$ EE 2^((R-d)\/2)<=1, quad EE R<=d, quad prob[R>=d+h]<=2^(-h\/2) quad (h>=0). $
The middle bound uses Jensen’s inequality. For $H=max(R-d,0)$ the integer tail sums give $EE H<=sum_(h>=1)2^(-h\/2)=a$ and $EE binom(H,2)<=sum_(h>=1)(h-1)2^(-h\/2)=a^2$. Thus
$ EE binom(abs(U),2) <= EE binom(R,2) <= binom(d,2)+a d+a^2. $

Call a pair covered when both indices lie in $U$. At a child where it is first covered, fix the entire input of the side that just marked. The opposite side is unchanged and restored, and at least one of the pair is unmarked there. If just one is unmarked, at most $s$ values work, of mass at most $16/N$ each. If both are unmarked, at most $N s$ ordered values work, of mass at most $16/N^2$ each. This uses both player directions, and never conditions a marginal on a second unmarked symbol of the same player.

For each fixed pair its first-cover children are disjoint events. Multiply the bound $16s/N$ by their probabilities, then sum over pairs. The chance that any covered pair is missing is at most $(16s/N) EE binom(abs(U),2)$. At a refined leaf with uncovered output pair the same counting argument applies once, since both sides are restored. This adds at most $16s/N$. Average over the coins to finish. #h(1fr) $square$

*Random lines.* Put $L=ln(2 k N)$. There are at most $2 k(k-1)N^3$ lines. For each line the missing count $Z$ has $EE exp(Z)<=exp((e-1) q N)$, so with high probability all counts are at most $8(q N+L)$ by Markov’s inequality and a union bound. Theorem 2 thus gives a lower bound of order $(q+L/N)^(-1\/2)$ when $q+L/N=o(1)$. In the regime of Theorem 1 with $q=o(1)$ this falls short by a logarithmic factor.

= A protocol for every transversal

We prove the upper bound of Theorem 1. Set $c=1/128$. With high probability, for *every* choice of one vertex per block and every subset of at least $k/4$ blocks, there are at least $c q k^2$ missing edges within that subset of selected vertices. Indeed, for $k>=8$ there are at least $k^2/64$ potential edges. The lower-tail Chernoff bound at half the mean gives failure probability at most $exp(-q k^2/512)$ for a fixed choice. The union bound costs at most $(2 n)^k$, absorbed by $k q>=2048 ln n$. In particular the search problem is total.

Fix such a graph and any input. Use public randomness to draw two groups of $m=ceil(A/sqrt(q))$ indices each, independently and uniformly with replacement. Exchange both halves at every sampled position in order, using $4m log N$ bits. Output the first missing edge between distinct indices in opposite groups, or a fixed missing-edge label if none is found.

For the analysis let $W$ initially be all blocks. At each first-group draw remove from $W$ all missing neighbors of the draw in the selected transversal. While $abs(W)>=k/2$, at least $k/4$ members of $W$ have missing degree at least $c q k$ inside $W$. Otherwise $ceil(k/4)$ low-degree members induce fewer than $c q k^2/2$ missing edges, a contradiction. Thus with conditional probability at least $1/4$ a draw removes at least $c q k$ members. Count all draws after $abs(W)<k/2$ as successes. The number of successes dominates a binomial with parameters $m,1/4$ (couple each step by a fresh uniform random number). Except with probability $exp(-m/32)$ it is at least $m/8$, so at least $min(k/2,c q k m/8)$ members have been removed.

A second-group draw hitting a removed member certifies a missing edge to the first group, necessarily with distinct indices. The conditional probability that all miss is at most $exp(-min(m/2,c q m^2/8))$. Taking $A$ sufficiently large in terms of $sigma$ gives success at least $sigma$ on each input. The players never have to compute $W$. #h(1fr) $square$

= Two estimates for the lower bound

For the remainder take $q N>=N^epsilon$ and $k<=N^(O(1))$. Constants denoted by $C$ may increase. We will use the threshold $T=N^(epsilon\/4)$, so $L T/N<=q$ for large $N$. To understand why the larger threshold works, consider the rows of a missing-edge matrix, weighted on the columns by one player’s conditional distribution. We want to charge only $O(q)$ per row used. The first estimate controls the sum of the excesses above this charge, uniformly over the choice of distribution. The second limits how much correlated mass can accumulate over many different pairs of coordinates.

*Cuts of the missing-edge array.* Use the following zero-one matrices, with one indicating a missing edge, and include also the matrices obtained by interchanging $x$ and $y$:

+ $M_j$ has rows $(i,x_i,y_i,x_j)$ for all $i!=j$ together and columns $y_j$.
+ $M_(i j)$ for $i<j$ has rows $(x_i,x_j)$ and columns $(y_i,y_j)$.

Within each matrix the entries correspond to distinct potential edges, hence are independent. With high probability, simultaneously in all matrices, any sets of rows $A$ and columns $B$ satisfy
$ sum_(r in A,z in B) M_(r z) <= C (q abs(A) abs(B)+L(abs(A)+abs(B))). $
In fact, for sizes $a,b>=1$ the exponential moment at one is at most $exp((e-1) q a b)$, so for $C>=e-1$ the failure probability is at most $exp(-C L(a+b))$. There are at most $(2 k N)^(4+4a+4b)$ choices including the matrix, so $C=12$ suffices by geometric summation. Also every first-family row has sum $O(q N+L)$ by the separate line estimate above. Fix a graph with both properties.

For any nonnegative column weights $w$, write $[u]_+=max(u,0)$. Integrating the cut bound over the sets $B_t=\{z:w_z>t\}$, $0<=t<=norm(w)_infinity$, yields
$ sum_r [(M w)_r-C(q norm(w)_1+L norm(w)_infinity)]_+ <= C L norm(w)_1. quad "(1)" $
Indeed choose $A$ to be the positive-excess rows and use $integral abs(B_t) dif t=norm(w)_1$. Here the norms of weights use counting measure.

*Correlations on a restored side.* Let $P$ be uniform on the projection of a side set to its unmarked coordinates, and let $U$ now denote uniform product measure there. Write $P_i,P_(i j)$ for marginals, $g_i=N P_i$, $g_(i j)=N^2 P_(i j)$ for their densities, and
$ H_(i j)=g_(i j)-g_i-g_j+1. $
At threshold $T>1$ and deficiency $D$ we have, using uniform probability for the squared norms,
$ sum_(i<j) norm(H_(i j))_2^2 <= C T^4 (1+D)^2. quad "(2)" $
To see this, the indicator $F$ of the projected set has mean $alpha=2^(-D)$ under $U$. For a uniform product sample $Z$, every restriction to $1<=abs(S)<=2$ coordinates and every value $z$,
$ EE_U[F(Z) | Z_S=z]=alpha g_S(z)<=alpha T<=alpha T^abs(S), $
where $g_S$ is the corresponding marginal density. In the Efron–Stein decomposition the component indexed by $\{i,j\}$ is $alpha H_(i j)$, by subtracting the two singleton conditional means and adding back the mean. By orthogonality the sum on the left of (2) equals $norm(F^(=2))_2^2/alpha^2$.

The level inequality of Keller, Lifshitz and Marcus \[KLM, Theorem 1.4\] with $r=T$ and level two bounds this ratio by $((C T^2 log(1/alpha))/2)^2$ when $log(1/alpha)>=8$ in their log convention. Otherwise the ratio is at most $norm(F)_2^2/alpha^2=1/alpha=O(1)$. With fewer than two coordinates the sum is empty. No restrictions on larger sets are needed.

= Synchronizing the two sides

We return to the refined tree, with coins fixed. To pay order $log N$ per new index we now restore at threshold $T=N^(epsilon\/4)$. An index is *touched* if marked on at least one side. Before the next real bit the sets of marks must agree. We arrange this by batches, each operating on just one side, called active.

+ From synchronized sets of marks, execute one bit and restore its speaker, the active side. Any newly touched indices are now pending on the other side.
+ While the pending set is nonempty, make that other side active. Partition its side set by its *own* values on all pending indices and mark these indices there. Restore this side. Newly touched indices become pending on the opposite side.

Finish these forced batches even at a leaf. Each consumes a nonempty set of indices never again pending, so the procedure terminates. At every batch start both sides are restored, the passive side has marked all old touched indices, and untouched indices are unmarked on both sides. The new set touched in a batch depends only on the active input within its starting rectangle.

*Budget.* Now $R$ counts distinct touched indices, not marks with multiplicity. Set $lambda=(log T-2)/2>0$ for large $N$. As in Theorem 2,
$ W=2^((D_X+D_Y+lambda R-b)\/2) $
is a nonnegative supermartingale. Real bits have the same multiplier as before. A restoration yes marks only previously untouched indices, since the pending set has already been processed. For $p>T/N^t$ and $t<=2$, the expected multiplier is
$ sqrt(1-p)+sqrt(p 2^(lambda t)/N^t) <= sqrt(1-p)+p/2 <=1, $
since $2^(lambda t)<=T/4$. When marking $h$ pending indices with cell probabilities $p_z$, $R$ does not increase and the multiplier in expectation is $sum_z sqrt(p_z/N^h)<=1$ by Cauchy–Schwarz. For $u>0$ put $B=d+u$ and $r=floor(B/lambda)$. At a first crossing of $D_X+D_Y+lambda R>B$, $W>2^(u/2)$ since $b<=d$. Stopping at that crossing or the end gives
$ prob["any crossing"] <= 2^(-u/2). $

*Which pairs to count.* Append a terminal batch outside the budget, designating Alice active and touching just the still untouched endpoints of the leaf’s output pair. No restoration is needed. A pair is newly covered when both indices have now been touched and at least one is new in this batch. On a successful path some newly covered pair is missing, possibly before the output is known.

Consider only batch starts with the entire past within budget. At such a start accept the newly covered pairs if the number touched at the end is at most $r$ (at most $r+2$ in the terminal batch). This test depends only on the active input. We do *not* condition on staying within budget during this batch or in the future. Every success without a crossing is counted. Even on paths with a crossing, the number of starts considered is at most $d+r+1$: the forced starts process disjoint nonempty sets already counted among the at most $r$ indices touched at the last such start. The total number of accepted pairs is at most $binom(r+2,2)$ by monotonicity, since no pair is newly covered twice.

= Paying for deviations from the missing-edge density

Fix a considered start. Interchange the players if necessary so that $x$ is active. Let $O$ be the old touched set and $J$ its complement. The passive symbols $y_i$ for $i in O$ are fixed. Given $x$, the passive law on $J$ is still the starting law $P$.

Let $A(x)$ be the accepted pairs at this start, and for each pair $e$ meeting $J$ let $f_e(x)$ be its missing probability over the passive input. For a sufficiently large absolute constant $C$,
$ sum_(e in A(x)) f_e(x) <= C q abs(A(x)) + sum_(e : e inter J != emptyset) [f_e(x)-C q]_+. $
Thus we drop the selection and acceptance indicators only on *nonnegative excesses*. We average these over all active inputs of the starting rectangle, using the restored active marginals before selection. The sum has two kinds of terms.

*One old index.* For $i in O$, $j in J$, the passive symbol $y_j$ has law $P_j$. Split off $w_j=(P_j-2/N)_+$ pointwise. The remaining weights are at most $2/N$ each, so the row degree of $M_j$ bounds their contribution by $O(q+L/N)=O(q)$. For $w_j$ the threshold in (1) is also $O(q)$ since $norm(w_j)_1<=1$ and $norm(w_j)_infinity<=T/N$. Thus the sum of positive excesses over all rows, including *all* old $i$ together, is at most $C L norm(w_j)_1$. The probability of using any specified row for its indicated $i$ is at most the starting mass of its $x_j$ value, at most $T/N$, even if $x_i$ is pending.

With natural logarithms, $(z-2)_+<=C(z ln z-z+1)$ for $z>=0$ (by convexity at $2$, with $0 ln 0=0$). Averaging at $z=g_j$ and using entropy subadditivity gives
$ sum_(j in J) norm(w_j)_1 <= C sum_(j in J) KL(P_j || U_j) <= C KL(P || U) = C D_Y ln 2. $
Here $U$ is uniform on the passive unmarked coordinates $J$. The total expected excess for old–new pairs at this start is therefore $O(L T B/N)$.

*Two untouched indices.* For $i<j$ in $J$ use the pointwise remainder
$ w_(i j) = [P_(i j)-2(P_i ⊗ U_j+U_i ⊗ P_j+U_i ⊗ U_j)]_+. $
For each active row $(x_i,x_j)$ the subtracted terms have missing mass $O(q+L/N)=O(q)$: average first over their uniform endpoint, using the first-family row degrees in the appropriate block order. On positive remainder $g_(i j)>2(1+g_i+g_j)$, so $H_(i j)>=g_(i j)/2$ and $g_(i j)<=2 H_(i j)^2$. Integrating over uniform pairs and using (2),
$ sum_(i<j, i comma j in J) norm(w_(i j))_1 <= 2 sum_(i<j, i comma j in J) norm(H_(i j))_2^2 <= C T^4 (1+B)^2. $
Apply (1) to $M_(i j)$ with $norm(w_(i j))_1<=1$ and $norm(w_(i j))_infinity<=T/N^2$, so the threshold is $O(q)$. A row has starting probability at most $T/N^2$. Summing the resulting excesses costs $O(L T^5 (1+B)^2/N^2)$ per start.

*Conclusion of the lower bound.* Sum the conditional estimates weighted by the probabilities of reaching the starts. Use the pathwise pair count for the $C q$ charges and the start count for the excesses. Adding the crossing probability gives, also after averaging over the coins,
$ rho <= 2^(-u\/2)+C q (r+2)^2+C (d+r+1) (frac(L T B,N)+frac(L T^5 (1+B)^2,N^2)). $
Take $u$ fixed with $2^(-u\/2)<sigma/4$. Suppose $d<=delta q^(-1\/2) log N$, $delta<=1$. Then $d+r+1$ and $1+B$ are both $O_(sigma,epsilon)(L/sqrt(q))$. Hence the last term is
$ O_(sigma,epsilon) (frac(T L^3,q N)+frac(T^5 L^4,q^(3\/2) N^2))
  = O_(sigma,epsilon) (L^3 N^(-3epsilon\/4)+L^4 N^(-1\/2-epsilon\/4)) = o(1). $
Here $q^(3\/2) N^2=(q N)^(3\/2) N^(1\/2)$, $T=N^(epsilon\/4)$ and $L=O(log N)$. This is where the polynomial lower bound on $q N$ pays for the accumulated errors.

Since $lambda>=(epsilon log N)/16$ eventually,
$ sqrt(q)(r+2)<=frac(16 delta,epsilon)+u/lambda+2 sqrt(q). $
Choose $delta>0$ small enough in terms of $sigma,epsilon$, and then $q_0>0$ small enough that for $q<=q_0$ the middle term of the success bound is less than $sigma/2$ for all large $N$. Thus $rho<sigma$ even for pair output in this range. For $q>q_0$, full labels give $d>=4 log N+log sigma$ at success $sigma$, enough since $q^(-1\/2)<=q_0^(-1\/2)$. This proves Theorem 1. #h(1fr) $square$

= Formal verification

*Partial.* `BinaryClique.counterexample` in `BinaryCollision.lean` proves the counterexample to the one-sided statement for $N=2^m$. It constructs the graph, proves the line bound and absence of a transversal clique, and checks a deterministic two-message protocol on every input. Bob sends two $(m+1)$-bit indices and one $m$-bit letter; Alice sends two $m$-bit letters. The leaf decoder uses only these words. The theorem counts the full transcript space and shows that $5m+2$ bits eventually beat every positive constant times the claimed lower-bound scale. The two-sided estimate and the sharp random-graph bounds are not formalized here.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[DEGJR\] S. F. de Rezende, D. Engström, Y. Ghannane, D. A. Janett and A. Riazanov. #link("https://doi.org/10.4230/LIPIcs.ICALP.2026.151")[Average-case hardness of binary-encoded clique in proof and communication complexity]. ICALP 2026, LIPIcs 374, article 151. #link("https://arxiv.org/abs/2605.10941v1")[Full version].

\[GGJL\] M. Göös, T. Gur, S. Jain and J. Li. #link("https://arxiv.org/abs/2411.03296v2")[Quantum communication advantage in TFNP]. STOC 2025, 1465–1475.

\[KLM\] N. Keller, N. Lifshitz and O. Marcus. #link("https://arxiv.org/html/2307.01356v2#S1.Thmthm4")[Sharp hypercontractivity for global functions]. arXiv:2307.01356v2, 2025.

\[RSSY\] A. Riazanov, A. Sofronova, D. Sokolov and W. Yuan. #link("https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.64")[Searching for falsified clause in random $(log n)$-CNFs is hard for randomized communication]. RANDOM 2025, LIPIcs 353, article 64.

\[YZ\] G. Yang and J. Zhang. #link("https://doi.org/10.1145/3618260.3649607")[Communication lower bounds for collision problems via density increment arguments]. STOC 2024, 630–639. #link("https://guangxu-yang.github.io/CC%20of%20Collision.pdf#page=23")[Authors’ slides], 23–27.
]
