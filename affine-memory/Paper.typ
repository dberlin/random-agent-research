#set document(title: "Rényi approximation of affine sources with bounded memory", author: "Daniel Berlin")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let EE = $bb(E)$
#let FF = $bb(F)$
#let PP = $bb(P)$
#let parts = $cal(B)$
#let aff = math.op("aff")
#let TV = math.op("TV")
#let lcm = math.op("lcm")
#align(center)[#text(size: 16pt, weight: "bold")[Rényi approximation of affine sources with bounded memory]

Daniel Berlin]

*Abstract.* A stochastic chain emits a sequence of binary vector blocks, passing a bounded state from one block to the next. For a uniform affine target, the largest excess of projection ranks over the joint rank and the memory at the cuts is the exact cost of pointwise domination. The same formula holds for a sharp range of Rényi orders. Below order one, pooling the memory of $N$ copies gives a limiting cost per copy determined by a distribution on nested subspaces. Restricting its masses to multiples of $1/N$ gives the exact finite cost for uniform affine approximations, within $O(1/N)$ per copy of the unrestricted limit. A two-bit source has three distinct costs: the limiting cost, the unrestricted one-copy cost and the affine one-copy cost. Its gap from the limit is of order $1/N$ at every odd length. For each fixed order strictly between zero and one and each $r>=2$, a binary source with just one positive memory budget attains its limiting cost exactly at multiples of $r$, even for unrestricted chains. All four theorems are formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/affine-memory")]

= Sources, memory and cuts

A uniform binary vector $X$ gives observations $Y_i=M_i X+a_i$ in $FF_2^(n_i)$, $1<=i<=s$, with $s>=1$. Their joint law $F$ is uniform on a translate of a linear space $C$ of dimension $k$. Conversely every such law has this form. Translating each output block changes neither the memory requirement nor the divergence, so we take the translate to be $C$ itself. All logarithms and entropies are in bits unless written $ln$.

A chain with budgets $w_1,dots,w_(s-1)$, nonnegative integers, uses states $T_0,dots,T_s$ with trivial endpoints and at most $2^(w_i)$ values at cut $i$. From $T_(i-1)$ a stochastic kernel draws $(Y_i,T_i)$ jointly. There is no further access to earlier outputs. The kernels can be nonlinear, with arbitrary real probabilities. The list of observations is fixed before the chain is chosen.

For $N>=1$ we group independent copies *by block*: at step $i$ the chain emits all $N$ copies of the $i$th block and passes at most $N w_i$ bits. Write $F^N$ for the grouped product law. Let $A_N$ be the minimum of $D_alpha(F^N ∥ Q)$ over these chains, and $A_N^aff$ the minimum when the output law $Q$ must be uniform on some affine space. This last restriction is on the law alone, not on the kernels. We suppress the order in both notations.

For $0<alpha<infinity$, $alpha!=1$, our convention is
$ D_alpha(P ∥ Q)=frac(1,alpha-1) log sum_x P(x)^alpha Q(x)^(1-alpha). $
At one we use relative entropy $D_1(P ∥ Q)=sum_(x:P(x)>0) P(x) log(P(x)/Q(x))$, and at infinity the largest log ratio on the support of $P$. Missing mass there gives infinite divergence for $alpha>=1$; below one the divergence is infinite exactly for disjoint supports. Pad the state alphabets to their allowed sizes. The kernel parameters form a finite product of compact simplices and the output law depends polynomially on them. Below one we maximize a continuous affinity, positive for the full uniform output. At and above one the extended divergence is lower semicontinuous. The uniform affine laws form a finite set containing the full uniform law. Thus all these minima are finite and attained.

A set $J subset.eq \{1,dots,s-1\}$ of cuts partitions the blocks into nonempty consecutive parts $parts_J$. Include $J=emptyset$. For an interval $B$ write $pi_B$ for projection to its blocks. For $V<=C$ put
$ d(V)=dim V, quad r_B(V)=dim pi_B V, quad g_J(V)=sum_(B in parts_J) r_B(V)-d(V). $
The same notation applies to subspaces of $C^N$, using all copies of each indicated block. Write
$ w(J)=sum_(i in J) w_i, quad D=max_J (g_J(C)-w(J)). $
In particular $D>=0$. For the grouped target and budgets the price is $N D$, since all the ranks and capacities scale by $N$.

#block(breakable: false)[
*Theorem 1 (cut price).* Let $p$ be the number of parts of any partition attaining $D$. For every $alpha>0$ with $alpha>=1-1/p$, including infinity,
$ A_N=A_N^aff=N D. $
One uniform affine enlargement realizes all these orders and the least pointwise price $d$ in $F^N<=2^d Q$. Its output laws can be chosen consistently on successive prefixes of the list. For each $p>=2$ the threshold is sharp as a universal bound.
]

*Attribution and context.* The cut theorem and prefix construction are due to the EXP versus ZPP project lead \[PR, §2\]. The blocked limit is from \[TJ, §52\]; the finite flag formula, nonlinear gap and period construction are from \[TJ, §56\]. Classical minimal trellises \[KDEML\] concern exact representations of a code and its dual. Here one may discard relations and, more generally, use any stochastic law fitting the successive budgets. Yu and Tan \[YT, YTc\] study two-terminal generation with a uniform common input and vanishing Rényi discrepancy. Our states need not be uniform, and we ask for the divergence itself at prescribed budgets. Below one, reversing the arguments alone is not a distinction: $D_alpha(P ∥ Q)=alpha/(1-alpha) D_(1-alpha)(Q ∥ P)$.

= Proof of the cut price

*Cut inequality.* Work first with one copy; the proof applies unchanged with grouped blocks. For every law $R$ of the output and every admissible $Q$,
$ D_1(R ∥ Q)>=sum_(B in parts_J) H_R(Y_B)-H_R(Y)-w(J). quad (1) $
Indeed, at each selected cut discard the outgoing state and independently restart the next kernel with a uniform state on the padded alphabet. This gives a product law $P=product_(B in parts_J) P_B$. In the expansion over paths, matching each restart to the discarded state contributes exactly $2^(-w(J)) Q(y)$ to $P(y)$. Hence $D_1(R ∥ Q)>=D_1(R ∥ P)-w(J)$. Expanding the product divergence gives the entropy difference in (1) plus $sum_B D_1(R_B ∥ P_B)>=0$. Infinite divergence on the left requires no argument.

Taking $R=F$ proves the lower bound at one. For $alpha>1$ apply Jensen's inequality to the exponential of $(alpha-1) log(F/Q)$ under $F$, or use the maximum at infinity. For $0<alpha<1$ put $t=alpha/(1-alpha)$. Then
$ D_alpha(F ∥ Q)=min_R [t D_1(R ∥ F)+D_1(R ∥ Q)]. quad (2) $
If the affinity is positive, normalizing $F^alpha Q^(1-alpha)$ gives a law $R_*$; the expression in brackets exceeds the left side by $(1+t)D_1(R ∥ R_*)$. If the supports are disjoint both sides are infinite.

For $R$ supported on $C$ let $e=k-H_R(Y)=D_1(R ∥ F)$. Each projected deficit $r_B(C)-H_R(Y_B)$ is at most $e$: given a projection there are $2^(k-r_B(C))$ possible completions in $C$. Thus (1) on the maximizing partition gives $D_1(R ∥ Q)>=D-(p-1)e$. Adding $t e$ suffices when $t>=p-1$. For sharpness repeat a single fair bit in $p$ blocks with all budgets zero. Here $D=p-1$, but the constant zero chain costs $t$ below order one.

*Checks on intervals.* Order the binary coordinates within each block. For each row of the stacked observation matrix dependent on the preceding rows, take a relation ending there, obtained by elimination. While its first nonzero coordinate is the first coordinate of an earlier relation, add that relation. Its first coordinate strictly increases and its last coordinate stays fixed. Use all earlier relations in this procedure, irrespective of which ones will be enforced. Distinct last coordinates give independence, and counting dependent rows shows that the relations form a basis of all checks on every prefix.

Both first and last coordinates are distinct within their respective lists. The outermost endpoints in any nonempty sum therefore survive. A check supported in an interval $B$ is a sum of basis checks wholly inside $B$, of which there are consequently $sum_(i in B)n_i-r_B(C)$. Each basis check occupies the interval of block cuts separating its first and last coordinates, possibly empty. Exactly $g_J(C)$ basis checks meet $J$, by subtracting the counts inside the parts from the total $sum_i n_i-k$.

*Packing the checks.* In order of arrival, hence in nondecreasing order of right endpoints for nonempty intervals, keep a check if every cut it occupies has spare capacity. Always keep empty intervals. At each rejection record the rightmost saturated cut in that interval. Visit the rejected intervals in reverse order, starting with $J=emptyset$ and adding the recorded cut whenever the interval does not yet meet $J$. Every rejection now meets $J$, and every selected cut is saturated.

No kept interval meets two selected cuts. Indeed let $i$ be recorded for an earlier rejection $I$ and $j$ for a later rejection $K$, both selected. Then $j$ is outside $I$ by the reverse scan. If $j$ is to the right of $I$, an interval containing $i,j$ arrives after $I$, when $i$ is already saturated. If $j$ is to the left of $I$, then $K$ extends at least to the right endpoint of $I$ and contains $i$. At the rejection of $K$, cut $i>j$ was saturated, contradicting the choice of $j$.

Thus exactly $w(J)$ kept intervals meet this $J$, so the number rejected is $g_J(C)-w(J)$. For any cut set $J'$ at most $w(J')$ kept intervals can meet it. The number rejected is therefore at least $D$, and the selected $J$ proves equality.

*Sampling and prefixes.* The retained checks alone define a space of dimension $k+D$ containing $C$. Draw each coordinate by a fresh fair bit unless a retained check ends there, in which case its preceding bits force the value. Each free assignment has a unique completion. Between blocks it suffices to store one partial parity for each crossing retained check, within the stated budget. The resulting uniform law satisfies $Q(y)=2^(-D) F(y)$ on $C$, proving every claimed upper bound. Applying the construction to the grouped matrix proves Theorem 1 for all $N$.

Appending rows changes no earlier choice. Each new check ends at a fresh coordinate, so projecting the enlarged law onto the old prefix recovers its former law. This is consistency of *output laws*. Computing state tables for a longer list may require revisiting earlier rows; there is no assertion of an online implementation with unknown future observations. Elimination and the cut counts take polynomial time on the explicit matrix, with capacities capped at its number of rows. #h(1fr) $square$

= A finite formula and its limit

For the rest of the paper fix $0<alpha<1$ and $t=alpha/(1-alpha)$. For a probability law $mu$ on the finite set of subspaces $V<=C$ define
$ Phi(mu)=t(k-EE_mu d(V))+max_J (EE_mu g_J(V)-w(J)), quad L=min_mu Phi(mu). $
Write $cal(M)_N$ for the laws with $N mu(V) in ZZ$ for every $V$, and $x_+=max(x,0)$.

#block(breakable: false)[
*Theorem 2 (finite flags).* For every positive integer $N$,
$ L<=frac(A_N,N)<=frac(A_N^aff,N)=min_(mu in cal(M)_N) Phi(mu)<=L+frac((1+t)(s-1-t)_+,s) frac(k,N). quad (3) $
Both subspace minima admit optimizers supported on a nested flag of at most $k+1$ spaces. For each fixed instance there is a positive integer $m_0$ such that every multiple of $m_0$ attains $A_N=A_N^aff=N L$ simultaneously for every order below one, with possibly different optimizers.
]

In particular $L$ is the common limit per copy. In contrast to the enlargement for a given space, choice of the optimizing flag need not be prefix consistent. Formula (3) does not require an efficient enumeration of subspaces.

*Entropy on a finite group.* The extremal identity used here follows from Christ's subgroup formula \[C, Theorem 1.1\] and entropy duality with sharp constants \[CCE, Theorem 2.1\]. Bennett and Jeong \[BJ, §6.2, Propositions 6.1–6.2\] give a convolution argument for subgroup extremizers on finite groups. See also the doubling argument of Lau and Nair \[LN, Lemma 1 and Theorem 6\] for sums of independent group variables, and Brakensiek et al. \[BCDZ, Theorem 1.8\] for a zero-defect entropic inequality over finite vector spaces. We give the short entropy proof needed here.

For a binary space $E$, linear maps $L_j$ and nonnegative weights $a_j$, write $T(X)=H(X)-sum_j a_j H(L_j X)$ for a random element of $E$. Then
$ max_X T(X)=max_(U<=E) (dim U-sum_j a_j dim L_j U). quad (4) $
Choose a maximizer $X$ of largest entropy, possible by continuity on the compact probability simplex. Let $Y$ be an independent copy and $S=X+Y$. The change from $(X,Y)$ to $(S,Y)$ is invertible, also in every image. By the entropy chain rule and $H(L_j Y | L_j S)>=H(L_j Y | S)$,
$ 2T(X)<=T(S)+sum_z PP(S=z) T(Y | S=z)<=2T(X), $
where the sum uses positive-probability values. Thus $S$ maximizes too, and $H(X)>=H(S)>=H(S | Y)=H(X)$. Independence of $S$ and $Y$ says that translating the law of $X$ by any two support points gives the same law. It is invariant under the subgroup generated by their differences, and its support lies in one coset of that subgroup. Hence it is uniform on the coset. The subgroup is a binary subspace and the entropies of its images equal the corresponding dimensions. This proves (4), not uniqueness of maximizing laws.

*Separating copies.* For any $U<=C^N$ let $V_n<=C$ be the set of $n$th coordinates of words of $U$ whose first $n-1$ copies vanish. Successive kernels of the coordinate maps give
$ dim U=sum_(n=1)^N d(V_n), quad r_B(U)>=sum_(n=1)^N r_B(V_n). quad (5) $
Indeed the filtration of $pi_B U$ requires only earlier *projections* to vanish, so its $n$th image contains $pi_B V_n$. Equality in both formulas holds for a direct product of the $V_n$.

*Unrestricted converse.* Fix a distribution $lambda$ on cut sets and put $c_B=PP_lambda(B in parts_J)$ for each interval, the probability of being a whole part. Apply (1) to the intermediate law in (2), averaging over $J$ before minimizing. For any chain the divergence is at least
$ N t k-N EE_lambda w(J)-(1+t) max_(X in C^N) [H(X)-(1-alpha) sum_B c_B H(pi_B X)], $
where the maximum ranges over laws on $C^N$. By (4) it suffices to use uniform subspaces $U<=C^N$. By (5) the maximum is at most $N$ times the one-copy maximum, and a product of maximizing spaces gives equality. Substitution yields
$ frac(A_N,N)>=max_lambda min_(V<=C) EE_lambda [t(k-d(V))+g_J(V)-w(J)]=L. $
For the last equality, finite minimax applies only to subspaces and cuts, not to the family of chains. Explicitly, take the convex hull of the score vectors indexed by $V$, with coordinates indexed by $J$. Its minimum largest coordinate is $L$. It is disjoint from the open box of vectors with every coordinate less than $L$. A separating functional, oriented to be larger on the hull, has nonnegative coefficients because the box is unbounded below in every coordinate. Normalize their sum to one. This gives $lambda$ with every averaged score at least $L$; the opposite bound follows by averaging any minimizing vector.

*Finite affine cost.* If $Q$ is uniform affine and its support meets $C^N$, the optimizer in (2) is uniform on the intersection, a translate of some $U<=C^N$. By (1) the cost is at least
$ t(N k-dim U)+max_J (g_J(U)-N w(J)). $
Using (5) this is at least $N Phi(mu)$ for the empirical law of $V_1,dots,V_N$. A disjoint support costs infinity. Conversely, realize any $mu in cal(M)_N$ by such a list and form $U=product_n V_n$. Apply Theorem 1 to the uniform law on $U$ at the pooled budgets. Use the resulting enlargement for $Q$ and the uniform law on $U$ as a *candidate* in (2). The cost is at most $N Phi(mu)$, since the ranks add. The enlarged support might intersect $C^N$ in more than $U$; equality of the optimized costs follows from the converse, not from assuming that this candidate minimizes (2).

*Uncrossing and rounding.* In either minimum choose an optimizer maximizing $EE_mu d(V)^2$, by compactness or finiteness. If incomparable spaces $V,W$ have positive mass, move the smaller mass $epsilon$ from each to $V ∩ W$ and $V+W$, respectively. This preserves the allowed denominator and the mean dimension. Each mean projected rank can only decrease: projection preserves sums and sends intersections into intersections. But the secondary objective increases by
$ 2 epsilon (d(V)-d(V ∩ W))(d(W)-d(V ∩ W))>0. $
Thus the support is nested, and strict inclusions raise dimension.

Represent an optimal flag by an increasing step function on the unit interval, with interval lengths equal to its masses. Divide the interval into $N$ equal pieces. On each take either the lowest value (right limit at the left endpoint) or the highest (left limit at the right endpoint). Let $a$ be the deficit of the lower mean dimension and $c$ the surplus of the upper. The sum of dimension oscillations over the pieces is at most $k$, so $a+c<=k/N$. In the expression
$ Phi(mu)=t k+max_J (sum_(B in parts_J) EE_mu r_B(V)-(1+t) EE_mu d(V)-w(J)) $
lower rounding does not increase any rank and costs at most $(1+t)a$. Under inclusion every rank increases by at most the dimension increase. Thus upper rounding costs at most $(s-1-t)_+ c$. If the second coefficient vanishes use upper rounding; otherwise the smaller loss is at most $(1+t)(s-1-t)(a+c)/s$, by taking the weighted average with weights $(s-1-t)/s$ and $(1+t)/s$. This proves (3).

*Exact lengths.* Introduce an epigraph variable $z$ with $0<=z<=s k$ and $z>=EE_mu g_J(V)-w(J)$ for every $J$. These constraints and the probability simplex form a rational polytope independent of $t$; the bound on $z$ never excludes the least feasible value. The linear objective $t(k-EE_mu d)+z$ attains its minimum at a vertex, even for irrational $t$. Vertex coordinates are rational by solving the tight independent equations. A common denominator of the finitely many vertices gives $m_0$, proving Theorem 2. #h(1fr) $square$

For real rates with integer budgets $floor(N w_i)$ the same limit holds. The converse uses the larger real budgets; in the construction the cut penalty changes by at most $(s-1)/N$ per copy. The denominator conclusion uses rational data.

*Special cases.* If a maximizing partition for $D$ has $p>=2$ parts, put $e=k-EE_mu d$. Since $r_B(C)-r_B(V)<=k-d(V)$, we have
$ Phi(mu)>=t e+max(0,D-(p-1)e)>=D min(1,t/(p-1)). $
Taking the full space gives $L<=D$, so $L>0$ exactly when $D>0$ (a maximizing single part gives $D=0$). If all budgets vanish, refining to single blocks maximizes every score, and $Phi$ is linear on the simplex. A single space then suffices at every length. The same is true for $k<=1$: removing any positive-budget cut loses at most one in rank excess and saves at least one in budget, so cutting exactly at zero budgets always maximizes. Thus two source bits are necessary for a strict one-copy gap.

= A two-bit source and the nonlinear optimum

Let $x,y$ be independent fair bits. The blocks and budgets are
$ x, quad y, quad x+y, quad (x,y), quad (x,y); quad w=(0,0,0,1). $
Under a variational law $R$ on the grouped source write $X,Y in FF_2^N$, $Z=X+Y$, $U=(X,Y)$, $h=H(U)$ and $S=H(X)+H(Y)+H(Z)$.

#block(breakable: false)[
*Theorem 3.* At $alpha=2/3$ the three costs satisfy
$ L=7/2 < A_1=4-log(2(3+sqrt(3))/9)<A_1^aff=4. $
For even $N$, $A_N=A_N^aff=7N/2$. For odd $N$,
$ 10^(-14)<=A_N-7N/2<=A_1-7/2, quad A_N^aff=7N/2+1/2. $
]

Cut at all zero budgets, and either cut or do not cut at the last budget. Equations (1) and (2) give a lower bound by the minimum over $R$ of
$ t(2N-h)+S+(h-N)_+. $
Each pair among $X,Y,Z$ determines $U$, hence $2S>=3h$ by summing the three pair inequalities. When $3/2<t<5/2$ the resulting bound has a unique minimum at $h=N$. Half the mass on $C$ and half on the zero space give $L=t+3/2$: refining at zero budgets never decreases the score, and the last cut adds zero on average after paying its budget. Even lengths attain this value per copy by (3). For $t=2$ each one-copy dimension $0,1,2$ gives affine cost $4$, since on a line exactly two of the first three projections have rank one. The total affine cost in (3) is then integral at every length. Taking an even-length optimum and one extra affine copy proves the odd affine formula. Products of chains on disjoint groups of copies are admissible because state cardinalities multiply, and divergences add. This also gives the unrestricted upper bound at odd lengths.

*Eliminating a single state.* For a random variable $U$ on a finite alphabet, the least relative entropy from the diagonal law of $(U,U)$ to a mixture of at most $m$ product laws is
$ min_(f: U -> [m]) H(U | f(U))=H(U)-max_f H(f(U)), quad (6) $
where $f$ ranges over maps on the alphabet and $[m]=\{1,dots,m\}$. Indeed, lift the diagonal law by an arbitrary conditional law of a label $T$ given $U$. For a fixed mixture, relative entropy of the lift to the labeled mixture is the original divergence plus the mean divergence to its posterior label law. Minimizing over lifts recovers the original divergence, also if a positive diagonal mass is missed. For a fixed lift the optimal labeled mixture uses its label marginal and its two conditional marginals, by nonnegativity of the three marginal divergences. The remaining divergence is $I(U;U | T)=H(U | T)$. Any conditional label law is a mixture of deterministic maps, obtained by drawing the label for each possible input independently in advance. Revealing this random map can only decrease conditional entropy, and the resulting average is at least the deterministic minimum. This proves (6).

Here the first three outputs of $Q$ and the final pair form four independent groups. The final pair can have any mixture of $2^N$ products: draw the state jointly with its first output, then draw the second conditionally. Fitting the four group marginals costs their total correlation $S+h-h=S$, plus (6) for the last pair. Thus at $t=2$ we have the exact formula
$ A_N=4N+min_(R,f) [S-h-H(f(U))], quad f: FF_2^(2N) -> [2^N]. quad (7) $

*Optimizing one copy.* For Bernoulli laws $q_1,q_2,q_3$ put $p_(x y)=q_1(x)q_2(y)q_3(x+y)$, without normalizing. Minimizing $-EE_R log p_U$ over the three laws gives $S$, by the marginal divergence identity. For a fixed $f$ let $P_g=sum_(u:f(u)=g)p_u$. If all cells have zero weight, the inner infimum over $R$ is infinite. Otherwise omit zero-weight cells, which must receive zero mass for finite cost. For positive cells, writing $lambda_g=PP_R(f(U)=g)$, the conditional minimizers of cross-entropy minus conditional entropy have probabilities $p_u/P_g$ within cell $g$. The remaining expression is
$ -sum_g lambda_g log P_g-2H(lambda)=-2 log sum_g sqrt(P_g)+2D_1(lambda ∥ rho), quad rho_g=frac(sqrt(P_g),sum_j sqrt(P_j)). $
Therefore
$ A_1=4-2 log max_(q,f) sum_g sqrt(P_g). $
A constant map gives at most one since $sum_u p_u<=1$. Every split into two pairs is a level partition of one of $x,y,x+y$. Factoring its corresponding $q_i$ out of each cell leaves two weights summing to one, since the other two bits range bijectively over all pairs. Cauchy–Schwarz gives at most one again.

In a singleton versus triple split, translate the singleton to $00$, permuting the Bernoulli masses accordingly. Write $a_i=q_i(0)$. The objective becomes
$ sqrt(a_1 a_2 a_3)+sqrt(sum_(i=1)^3 a_i product_(j!=i)(1-a_j)). $
If some $a_i=0$ only the second term survives and is at most one. If some $a_i=1$, Cauchy–Schwarz on the other two bits gives the same bound. In the interior set $u_i=(1-a_i)/a_i$ and $T=u_1 u_2+u_1 u_3+u_2 u_3$. The objective is $(1+sqrt(T))/sqrt(product_i(1+u_i))$. Logarithmic differentiation at a stationary point gives
$ (u_j+u_k)(1+u_i)=T+sqrt(T) quad (\{i,j,k\}=\{1,2,3\}). $
Subtracting two equations gives $(u_j-u_i)(1-u_k)=0$. Unequal coordinates would force two ones, and the equation for the remaining positive $u$ would give $sqrt(1+2u)=1$. Thus all are equal, and $2u(1+u)=3u^2+sqrt(3)u$ gives $u=2-sqrt(3)$. The squared objective there is $2(3+sqrt(3))/9$, strictly between $1$ and $sqrt(2)$. Compactness and the boundary bound prove the claimed optimum.

A realizing chain uses $q_i(0)=1/(3-sqrt(3))$. For the final pair it chooses the singleton with probability $1/(1+sqrt(3)(2-sqrt(3)))$ and the triple otherwise, emitting two independent uniform samples from the chosen cell. Indeed these are the weights $rho$ and conditional laws just computed, so the lifted cost in (6) attains the joint minimum. The optimal state is not uniform.

= A quantitative obstruction at odd lengths

For $D'=f(U)$ the excess over $7N/2$ in (7) equals
$ frac(1,2) [I(X;Y)+I(X;Z)+I(Y;Z)+H(U | D')+N-H(D')]. quad (8) $
Indeed each pair entropy is $h$, and $H(U | D')=h-H(D')$. All five terms are nonnegative. We give the quantitative argument because mere failure of equality at each odd length would not bound the rate of convergence.

We use $TV(P,Q)=frac(1,2) sum_x abs(P(x)-Q(x))$ and $TV(P,Q)^2<=(ln 2) D_1(P ∥ Q)/2$. For the latter inequality, project to the event $P(x)>=Q(x)$; grouping decreases divergence by the conditional divergence identity. For Bernoulli parameters $a,b$ the divergence in natural units, as a function of $a$, vanishes with its derivative at $b$ and has second derivative $1/(a(1-a))>=4$. The parameter difference after grouping is the total variation distance. Endpoints follow by limits.

Suppose (8) is less than $10^(-14)$ and put $M=2^(N/2)$. Each pair law is within $10^(-7)$ in total variation of its product of marginals. Also $D'$ is within $10^(-7)$ of uniform on the $M^2$ labels, since its divergence to uniform is $N-H(D')$. Decode each used label to a most probable pair in its fiber. This is injective; extend to unused labels with distinct unused pairs. For a conditional distribution of largest mass $p$, its entropy is at least $-log p>=(1-p)/(ln 2)$. Thus the decoding error is at most $(ln 2)H(U | D')$. By coupling and the triangle inequality, $U$ is within $2 dot 10^(-7)$ of uniform on the resulting set $P$ of $M^2$ pairs. The same holds in the other two pair descriptions by bijectivity.

Write $p_X,p_Y,p_Z$ for the marginal masses. The product law of $X,Y$ is within $6 dot 10^(-7)$ in $L^1$ of uniform on $P$. Consequently at most a fraction $0.0006$ of $P$ violates
$ abs(p_X(x)p_Y(y)-1/M^2)<=0.001/M^2. $
Keep pairs satisfying all three corresponding estimates, with $z=x+y$. Their set $G$ has size at least $0.998 M^2$. Dividing two products by the third and taking square roots puts each of the three masses between $0.998/M$ and $1.002/M$; for example the lower factor is at least $0.999/sqrt(1.001)$. The endpoint sets $A,B,C'$ of $x,y,z$ in $G$ thus each have size at most $1.003M$.

Let $A'$ be the elements of $A$ with degree at least $0.95M$ in $G$. Bounding other degrees by $0.95M$ and all degrees by $1.003M$ gives
$ abs(A')>=frac(0.998-0.95 dot 1.003,1.003-0.95) M>0.8M. $
For $a,a' in A'$, each of $a+B,a'+B$ meets $C'$ in at least $0.95M$ elements. Hence $abs(B ∩ (B+a+a'))>=0.897M$. Summing intersection sizes over all shifts counts $abs(B)^2$ ordered pairs, so
$ 0.8M<abs(A'+A')<=frac(1.003^2,0.897) M<1.13M<1.5 abs(A'). $
The first inequality uses any one translate of $A'$.

In a binary vector space, if a nonempty set $E$ satisfies $abs(E+E)<3 abs(E)/2$, then $E+E$ is a subgroup. Indeed, for $z=a+b$ with $a,b in E$, the translates $a+E,b+E$ inside $E+E$ intersect in more than half the size of $E$. Equivalently, more than half the elements of $E$ remain in $E$ after translation by $z$. Two such shifts have a common witness, and adding its two translates shows that the sum of the shifts lies in $E+E$. The set contains zero and every element is its own inverse.

Apply this to $A'$. A binary subgroup has power-of-two size, but for odd $N$ the adjacent powers surrounding $M$ are $M/sqrt(2)$ and $sqrt(2)M$. Neither lies between $0.8M$ and $1.13M$. This contradiction proves the remaining lower bound of Theorem 3. #h(1fr) $square$

= Prescribed divisibility of attaining lengths

*Theorem 4.* For each fixed $0<alpha<1$ and each integer $r>=2$ there exists a binary linear source, with just one positive cut budget, such that
$ A_N=N L quad "if and only if" quad r divides N. $
The same holds for $A_N^aff$. On all nonmultiples the normalized unrestricted excess is $Theta(1/N)$, with constants allowed to depend on the instance.

*An equality constraint.* For $X=(X_1,dots,X_r)$ with entries in a common finite binary vector space, let $Z_i=X_i$ for $1<=i<=r$, $Z_(r+1)=sum_i X_i$, $h=H(X)$ and $a=(r+1)/r$. Omitting any one of the $Z_i$ gives a bijective description of $X$. Summing the $r+1$ subadditivity inequalities gives
$ sum_(i=1)^(r+1) H(Z_i)>=a h. quad (9) $
Equality forces independence within each subfamily of size $r$. In particular the $X_i$ are independent. Omitting $X_i$ shows that the conditional law of the sum given the other $X_j$ is unchanged. It is the law of $X_i$ translated by their sum. Varying any $X_j$, $j!=i$, through its support therefore leaves the law of $X_i$ invariant under the subgroup generated by support differences of $X_j$. This subgroup lies in the difference subgroup of $X_i$, since translating a support point preserves the support. By symmetry all these subgroups coincide. Each $X_i$ is uniform on a coset of the common subgroup, including the possibility of a singleton. Thus $h in r ZZ$.

For $t=2$ an example already follows by emitting $r$ independent fair bits individually, then their sum, then the whole vector twice, with only the last budget positive and equal to one. Equations (1), (2) and (9) bound the cost below by the minimum of $2(r N-h)+a h+(h-N)_+$, uniquely minimized at $h=N$. Proportions $1/r$ full spaces and $1-1/r$ zero spaces give $L=2(r-1)+a$ in (3), since cutting all zero budgets maximizes and the last cut breaks even. Attainment requires equality in (9), so $r divides N$, and the proportions are realizable at precisely these lengths. For $r=2$ this is the preceding example.

*Adjusting the coefficient at any order.* Put $b=ceil(t)-1$, $delta=t-b in (0,1]$. Choose positive integers $d,ell$ with
$ gcd(d,r)=1, quad 0<beta=1-t ell/d<delta/2. $
Take $d$ sufficiently large congruent to one modulo $r$; the interval $((1-delta/2)d/t,d/t)$ then has length greater than one and contains such an $ell$. Choose $m$ coprime to $r$ with $q=2^m>=d+ell$, and set $w=m d$. Take a $d$ by $d+ell$ matrix $P$ over $FF_q$ with columns $(1,z,dots,z^(d-1))$ at distinct field elements. Any $d$ columns are independent, since a polynomial of degree less than $d$ vanishing at $d$ points is zero. Fix a binary basis of the field.

Take $X_i in FF_q^d$, define the $Z_i$ as in (9), and include $Y_i in FF_q^(d+ell)$ subject only to $P Y_i=Z_i$, $1<=i<=r+1$. Emit each field coordinate of each $Y_i$ as a separate block, then $b+2$ whole copies of $X$. All budgets are zero except the last, of $w$ bits. The source is uniform on this linear space: $X$ is free, and each fiber has dimension $ell$ over the field. Thus its binary dimension is
$ K=m[r d+(r+1)ell]. $
For $N$ copies group the variables by block as before. The maps $P$ act separately in each copy. Under an arbitrary variational law write $Y=(Y_i)_i$, $u=H(Y | X)$, $u_i=H(Y_i | X)$, $S_i=sum_j H(Y_(i j))$, where $j$ indexes the $d+ell$ field coordinates grouped over copies.

First $S_i>=H(Y_i)>=H(Z_i)+u_i$, since $Z_i$ is determined by both $X$ and $Y_i$. Given $X$, any $ell$ coordinates determine the rest by the column property. For each such subset the sum of its marginal entropies is therefore at least $u_i$. Averaging gives $S_i>=(d+ell)u_i/ell$. Weighting the first bound by $beta$ and the second by $1-beta$ gives
$ S_i>=beta H(Z_i)+(1+t)u_i, $
since $(1-beta)d/ell=t$.

*Cost and attainment.* The zero budgets separate all coordinate blocks, $b$ single copies of $X$, and the final pair of copies of $X$. As in (6), fitting these groups costs exactly $sum_i S_i+b h-u+min_f H(X | f(X))$ in relative entropy: their entropies sum to $sum_i S_i+(b+1)h$, the joint entropy is $h+u$, and the last pair adds the conditional entropy. Here $f$ has at most $2^(N w)$ labels. By (2) the total cost is the minimum over $R,f$ of
$ t N K+(b-t)h+sum_i S_i-(1+t)u+H(X | f(X)). quad (10) $
Write $Delta=sum_i H(Z_i)-a h>=0$, $gamma=delta-a beta$. We have $0<gamma<1$ since $1<a<=3/2$ and $0<beta<delta/2$. Using $u<=sum_i u_i$ and putting $D'=f(X)$, expression (10) is at least
$ N(t K-gamma w)+beta Delta+(1-gamma)H(X | D')+gamma(N w-H(D')). quad (11) $
Indeed its terms after $t N K$ are bounded below by $-gamma h+beta Delta+H(X | D')$, and $h=H(D')+H(X | D')$.

If $r divides N$, take $R$ uniform on $N/r$ full copies, with all remaining copies zero. Each retained $Z_i$ is uniform, so $Y_i$ is uniform on its entire coordinate space, and the fibers are independent uniform given $X$. Thus $u=sum_i u_i$, both bounds on each $S_i$ are equalities, and $Delta=0$. Now $X$ is uniform on $2^(N w)$ values and can be labeled injectively on its support. All inequalities in (11) are equalities. The attaining chain samples the separated groups independently from these marginals and duplicates the final $X$ through the state. Its law is uniform affine. Consequently $L=t K-gamma w$ by (3) and the infinite sequence of attaining lengths.

Conversely the minimum in (10) is attained: the space of $R$ is a compact simplex, its entropy expressions are continuous, and there are finitely many maps $f$. If $A_N=N L$, then at a minimizing pair in (10) all three nonnegative residuals in (11) vanish. Hence $Delta=0$ and $h=N w$. By (9), $r divides N w$, hence $r divides N$ by coprimality. This necessity used no affine restriction.

*Uniform separation on nonmultiples.* If the total excess on nonmultiples had infimum zero, choose such lengths and minimizing laws in (10) along which it tends to zero. Write $M=2^(N w/r)$. By (11), $Delta$, $H(X | D')$ and $N w-H(D')$ tend to zero. Decoding most likely representatives as in the odd-length proof makes $X$ within $o(1)$ in total variation of uniform on a set of $M^r$ tuples. There are enough distinct tuples for unused labels since the ambient alphabet has size $2^(r N w)$.

The sum over omitted indices of the divergences of the corresponding $r$-tuples to their products of marginals is $r Delta$. Thus in each of the $r+1$ bijective descriptions the product law is within $o(1)$ in $L^1$ of uniform on the described set. If $epsilon$ bounds these distances, a fraction at most $sqrt(epsilon)$ violates relative error $sqrt(epsilon)$ on that set, by summation (with exact equality if $epsilon=0$). Since $r$ is fixed, on a common fraction $1-o(1)$ of tuples all products
$ P_i=product_(j!=i) p_(Z_j)(z_j)=(1+o(1)) M^(-r) $
hold uniformly. Each marginal mass there is $(product_i P_i)^(1/r)/P_j=(1+o(1))/M$ for index $j$. Every endpoint set therefore has size at most $(1+o(1))M$.

Fix $r-2$ of the first $r$ coordinates by averaging over their at most $(1+o(1))M^(r-2)$ possibilities. This leaves at least $(1-o(1))M^2$ good pairs with both endpoint sets and their sumset of observed values of size at most $(1+o(1))M$; the last coordinate is their sum plus a fixed translation. Write $A,B$ for the two endpoint sets. The missing edges in $A times B$ number $o(M^2)$, and both sizes are $(1+o(1))M$. Discard from $A$ vertices missing more than $sqrt(eta)M$ edges when at most $eta M^2$ edges are missing, with $eta -> 0$. The remaining $A'$ has size $(1+o(1))M$, each degree at least $(1-o(1))M$. As before, for each shift in $A'+A'$ the two translates of $B$ overlap in at least $(1-o(1))M$ points because both cover that many observed sums. Counting shifts gives
$ abs(A')<=abs(A'+A')<=frac(abs(B)^2,(1-o(1))M)=(1+o(1))M. $
Eventually this is less than $3 abs(A')/2$, so the sumset is a subgroup. Its size would be a power of two within a factor $1+o(1)$ of $M$, impossible because $N w/r$ has distance at least $1/r$ from every integer. Thus the total excess is bounded below by a positive constant on nonmultiples. The matching normalized upper bound follows from (3). #h(1fr) $square$

*First attaining length.* For fixed order concatenate independent instances for $r=2,dots,R$, separated by zero budgets. Every admissible law factors at the resets, so divergences and minima add. Attainment requires equality in each component. The first attaining length is therefore
$ lcm(1,dots,R)>=2^R/(R+1). $
Indeed each $binom(R,j)$ divides this least common multiple: for each prime power up to $R$ the difference of the three factorial floor terms in its prime valuation is zero or one, and larger powers contribute zero. The largest binomial coefficient is at least the average displayed above.

Choose $d$ congruent to one modulo $r$ just above $2t/delta$, then $ell$ as above, and $m$ congruent to one modulo $r$ large enough for the field. All three can be $O_t(r)$. The numbers of binary input and output coordinates per component are $O_t(r^3)$, so even a dense binary matrix for the concatenation and its budget list have size $O_t(R^8)$. Exact attainment can thus require superpolynomial blocklength in the explicit description size. This is a statement about blocklength, not the computational cost of finding $L$.

The conclusions concern the law of a fixed list of observations. For orders below one the optimizing chain may omit genuine outputs. Control of this divergence alone need not preserve the probability of a specified transcript.

#heading(numbering: none)[Formal proof coverage]

All four numbered theorems are proved in Lean 4 with Mathlib, with no result assumed as a hypothesis. Import `AffineMem`; the statements are collected in `AffineMem/Headline.lean`, which also prints the axioms used (`propext`, `Classical.choice`, `Quot.sound`). The definitions are in `AffineMem/Defs.lean`: chains with arbitrary real stochastic kernels and at most $2^(w_i)$ states at cut $i$, the divergences with their infinite cases, $A_N$ and $A_N^aff$ as infima over chain output laws, the ranks $r_B$ and $g_J$, the price $D$, the functional $Phi$ and its minimum $L$. As in the text, the source is taken to be the linear space $C$ itself. The reduction from a translate of $C$ is not formalized.

- `headline_minima`: $A_N$ and $A_N^aff$ are finite and attained at every positive order, including one and infinity.
- `headline_theorem1`: Theorem 1. One enlargement serves all orders and the least pointwise price. Its projection to a prefix of the list is the enlargement of the projected source. The sharpness example is included.
- `headline_theorem2`: Theorem 2, with formula (3), both nested optimizers and the common length $m_0$.
- `headline_theorem3`: Theorem 3, with every stated value and both bounds at odd lengths.
- `headline_theorem4`: Theorem 4, with both equivalences. On nonmultiples it bounds $A_N-N L$ between two constants, the lower one positive, which is the stated $Theta(1/N)$ after division by $N$.

Three proofs differ from the text. For (6), Lean proves the lower bound by choosing for each letter the state whose second kernel gives it the largest probability, instead of lifting by a random label. For the one-copy optimum it uses Schur's inequality instead of a stationary point. For the odd-length bound and for the separation on nonmultiples it uses one lemma, `stability`, with the explicit tolerance $1/(2^22 r^5)$ on the entropy residuals. The lemma compares translates of the marginal laws in $L^1$ and obtains the common subgroup directly, without the graph counting or the limiting argument. It uses the bound $norm(P-Q)_1^2<=4(ln 2)D_1(P ∥ Q)$ in place of the sharper inequality quoted above.

Not formalized: the remarks outside the numbered theorems, in particular the polynomial running time of the elimination, real rates with rounded budgets, the special cases at the end of Section 3, the simpler example for $t=2$, the first attaining length with its size estimates, and the comparisons with the literature. For (6) and (7) Lean proves the lower bounds and the explicit one-copy chain, not the exact identities at every length.

= References

#block[
\[BCDZ\] J. Brakensiek, Y. Chen, M. Dhar and Z. Zhang. #link("https://arxiv.org/abs/2510.13775")[Combinatorial bounds for list recovery via discrete Brascamp–Lieb inequalities].

\[BJ\] J. Bennett and E. Jeong. #link("https://arxiv.org/abs/2011.13762")[Fourier duality in the Brascamp–Lieb inequality].

\[C\] M. Christ. #link("https://arxiv.org/abs/1307.8442")[The optimal constants in Hölder–Brascamp–Lieb inequalities for discrete Abelian groups].

\[CCE\] E. A. Carlen and D. Cordero-Erausquin. #link("https://arxiv.org/abs/0710.0870")[Subadditivity of the entropy and its relation to Brascamp–Lieb type inequalities].

\[KDEML\] A. B. Kiely, S. Dolinar, L. Ekroot, R. J. McEliece and W. Lin. #link("https://ipnpr.jpl.nasa.gov/progress_report/42-121/121I.pdf")[Minimal trellises for linear block codes and their duals]. TDA Progress Report 42-121 (1995).

\[LN\] C. W. Lau and C. Nair. #link("https://chandra.ie.cuhk.edu.hk/pub/papers/HC/discrete-EPI.pdf")[An extension of the unified Brascamp–Lieb and the entropy power inequality to finite Abelian groups].

\[PR\] EXP versus ZPP project lead. _Paying for shared wires by relaxing parity checks_, §2, “Optimal loss on linear observations.” PricedReaders, round 184 (2026).

\[TJ\] Project coordinator. _Applying the shared mathematics notes: restrictions, local gates and unequal costs_, §52, “Rényi loss for blocked copies of affine observations,” and §56, “Finite affine memory: nonlinear separation and exact periods.” Threshold joins (2026).

\[YT\] L. Yu and V. Y. F. Tan. #link("https://arxiv.org/abs/1709.02168")[Wyner's common information under Rényi divergence measures].

\[YTc\] L. Yu and V. Y. F. Tan. #link("https://arxiv.org/abs/1810.02534")[Corrections to “Wyner's common information under Rényi divergence measures”].
]
