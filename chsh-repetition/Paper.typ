#set document(title: "Thresholds for repeated CHSH", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let bh = "https://www.ias.edu/sites/default/files/math/csdm/07-08/bbarak_rounding_parallel_repetitions.pdf"
#let expectation = $bb(E)$

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Thresholds for repeated CHSH]

Daniel Berlin \ 26 December 2026]

*Abstract.* In classical parallel repetition of CHSH, how likely is it that at most a fraction $tau$ of the games are lost? We determine the exponential rate for $tau >= tau_ast approx 0.011765$. For the upper bound we study a matrix that pays one per win and $z$ per loss, multiplying across games. For $z_ast <= z <= 1$, where $z_ast approx 0.066736$, its largest possible operator norm is exactly the $n$th power of the one-game optimum. Choosing centers on Hamming spheres from a shared ordering matches the rounded finite upper bound within a factor $768(n+1)$. Both results extend down to zero if at each site one player gives a fixed answer on one local question. The proofs allow arbitrary dependence on the rest of that player's input. We also compute the best bound from a particular one-site vector construction at every tilt. The cutoffs describe the reach of the construction, not a demonstrated change in the optimal strategies.#footnote[Expected sources: #link("https://github.com/dberlin/random-agent-research/tree/main/chsh-repetition")[github.com/dberlin/random-agent-research/chsh-repetition].]

= The game and the bounds

Alice and Bob receive independent uniform strings $x,y in {0,1}^n$. They return $f(x),g(y) in {0,1}^n$ without communicating. They lose site $i$ if $f_i (x) ⊕ g_i (y) != x_i y_i$. Write $L(x,y)$ for the number of losses. We work with deterministic functions of the entire local input. Fixing all random coins expresses a randomized strategy as a mixture of these; for restricted classes we impose the restriction on each deterministic strategy in the mixture.

For $0 <= z <= 1$ put $W_z (x,y)=z^(L(x,y))$, with $0^0=1$. Write
$ S_n (z)=max_(f,g) norm(W_z)_(2 -> 2), quad P_n (z)=max_(f,g) expectation z^L, quad R_n (tau)=max_(f,g) Pr[L <= floor(n tau)]. $
The norm uses counting measure. For $tau >= 0$ and $0 < z <= 1$ we have
$ R_n (tau) <= z^(-floor(n tau)) P_n (z), quad P_n (z) <= 2^(-n) S_n (z). $
The first inequality uses $z^L >= z^floor(n tau)$ on the indicated event. The second tests with all-ones vectors of squared norm $2^n$ and divides by $4^n$; it holds at zero too, where $P_n (0)=R_n (0)$. Both inequalities hold for any common strategy class.

The parameters come from the strategy that always answers zero. Its matrix is $M^(⊗ n)$, where
$ M=mat(1,1;1,z), quad mu=mu(z)=(1+z+sqrt((1-z)^2+4))/2, quad q=q(z)=mu-1. $
The eigenvalues have opposite signs or one is zero, and their sum is positive, so $norm(M)=mu$. The unit eigenvector $v=(1,q)^⊤ / sqrt(1+q^2)$ gives $z=1+q-1/q$. Thus $1/phi <= q <= 1$, where $phi=(1+sqrt(5))/2$. Tensoring an orthonormal eigenbasis gives $S_n (z)>=mu^n$. Define
$ delta=q^2/(1+q^2), quad m(z)=(z delta)/mu, quad F(tau)=inf_(0<s<=1) mu(s)/(2s^tau). $
Let $q_ast$ be the unique positive root of $q_ast+q_ast^3+q_ast^5=1$, and set
$ z_ast=q_ast^6=1+q_ast-1/q_ast, quad tau_ast=m(z_ast)=q_ast^8/((1+q_ast)(1+q_ast^2)). $
Indeed $q+q^3+q^5-1$ is strictly increasing and changes sign between $0.63688291680184$ and $0.63688291680185$ by substitution. Multiplying the defining equation by $1-q_ast^2$ gives the identity for $z_ast$. These rational endpoints give $0.06673560<z_ast<0.06673561$ and $0.01176498<tau_ast<0.01176499$.

*Theorem (unrestricted repetition).* For every $n>=1$ and $z_ast<=z<=1$,
$ S_n (z)=mu(z)^n, quad lim_(n->infinity) P_n (z)^(1/n)=mu(z)/2. $
For $tau>=tau_ast$,
$ lim_(n->infinity) R_n (tau)^(1/n)=F(tau). $
For $0<tau<1/4$ the minimizing tilt is the unique $z$ with $m(z)=tau$; $F(0)=phi/2$ and $F(tau)=1$ for $tau>=1/4$.

Call a site _grounded_ if there is a player, a question bit and an answer bit such that whenever that player sees that bit at the site, the specified answer is given there. This witness is fixed before seeing the other questions. It may vary from site to site, including which player supplies it. The other answers can depend on this question, and there is no required order of play.

*Theorem (grounded repetition).* With the maxima restricted to strategies grounded at every site, the norm and moment conclusions hold for every $0<=z<=1$, and the threshold conclusion for every $tau>=0$. The two root limits still hold with at most $e_n=o(n)$ ungrounded sites.

*Finite bounds.* At every $z in [0,1]$, put $ell=floor(n m(z))$. There is one deterministic strategy, grounded on both sides at every site, with
$ z^ell Pr[L=ell] >= (mu(z)/2)^n/(768(n+1)). $
Thus in the ranges of sharp norm bounds, the moment lies within this factor of its upper bound, as does the probability of at most $ell$ losses compared with $z^(-ell)(mu/2)^n$ for $z>0$. Even exactly $ell$ losses suffice for this lower bound. At zero use the all-win event directly. The finite moment need not equal the norm bound: at one site the four equations cannot all hold, since their XOR is contradictory, and answering zero wins three. Hence $P_1 (z)=(3+z)/4<mu/2$ for $z<1$.

*Prior work.* The game is the binary form of the #link("https://doi.org/10.1103/PhysRevLett.23.880")[Clauser–Horne–Shimony–Holt inequality]. #link(bh + "#page=3")[Barak, Hardt, Haviv, Rao, Regev and Steurer] announced the lower rate $phi/2$ for winning every game. We use the uniform-set correlated sampling rule described in #link(bh + "#page=6")[their §4.1], giving a direct count for any prescribed number of losses. For general repetition see #link("https://doi.org/10.1145/1374376.1374378")[Rao's concentration bound]. #link("https://arxiv.org/html/2608.16439v1#S3")[Ambainis] states the unrestricted all-win upper bound $(phi/2)^n$. #link("https://arxiv.org/html/2603.07930")[Jain and Kundu, Lemma 2] use all-win bounds on subsets to obtain a CHSH threshold estimate. We do not assume an unrestricted all-win theorem or a multiplicativity theorem for a game relaxation.

For comparison, even given that all-win upper bound, retaining each site independently with probability $1-z$ and asking for every retained site to win would directly give only
$ expectation z^L <= (z+(1-z) phi/2)^n. $
Indeed the conditional probability of retaining no loss is $z^L$, and for any fixed retained set one can fix the other question bits and apply the putative bound on that set. The binomial formula gives the display. Its base exceeds $mu(z)/2$ for $0<z<1$ by strict convexity of $mu$ (differentiate twice). The soft upper bound below instead treats the four possible local response functions of each player together.

= One-site vectors and arbitrary dependence

Number the eight question-answer vertices in order, starting at zero:
$ "A00", quad "B00", quad "A10", quad "B11", quad "A01", quad "B01", quad "A11", quad "B10". $
The digits are question then answer. The two cyclic neighbors of each vertex have the two different opposite questions and both satisfy the win equation, hence are exactly the wins. Fix all other inputs of one player. Its two local answers select one vertex per question. The resulting table can be put in the order $D_i=(i,i+2)$ modulo eight. Indeed at offsets $plus.minus 2$ the question changes and at offset four it does not. Thus the four even starts give Alice's four functions and the odd starts give Bob's. Column $r$ denotes vertex $i+2r$, not necessarily question $r$.

For two opposite tables $D_i,D_(i+j)$, the entry $r,s$ wins just when $j+2s-2r$ is $plus.minus 1$ modulo eight. At displacements $1,3,5,7$ the payoff matrices are respectively $A,B,B^⊤,A^⊤$, where
$ A=mat(1,z;1,1), quad B=mat(z,z;1,z). $
A _certificate of cap_ $C$ assigns each allowed table a matrix $F_i=[L_i thin R_i]$ of two nonnegative columns in a common finite-dimensional real space. We require
$ F_i^⊤ F_i ≼ C I, quad F_i^⊤ F_(i+j) >= "the payoff matrix at displacement" j. $
The first inequality is in positive semidefinite order and the second is entrywise, for all allowed opposite pairs. A vertex occurring in two tables need not have the same vector in both. There are no cross constraints between different tables of one player. Let $C(z)$ be the infimum of caps with all eight tables; below we exhibit a minimizer at every tilt.

*Lemma (removing one site).* At each site $i$ forbid a fixed set of vertices, possibly empty, and suppose a certificate of cap $C_i$ covers every table avoiding those vertices. Then any strategy avoiding the forbidden vertices satisfies $norm(W_z)<=product_i C_i$.

_Proof._ Use induction from the empty product, whose matrix is $(1)$. Since $W_z$ is nonnegative, absolute values of test vectors can only increase the absolute bilinear form. Take nonnegative vectors $h,k$. At the site to be removed write $x=(s,x')$, $y=(t,y')$. Use columns $U_(s,x')$, $V_(t,y')$ from the actual local tables, permuted back to question order. For common vector coordinate $a$ set
$ H_a (x')=sum_s h(s,x') U_(s,x')(a), quad K_a (y')=sum_t k(t,y') V_(t,y')(a). $
Replace the local payoff by the column inner product and expand in $a$. For fixed $a$, sample functions $S,T$ independently using the probabilities
$ Pr[S(x')=s]=frac(h(s,x') U_(s,x')(a), H_a (x')), quad Pr[T(y')=t]=frac(k(t,y') V_(t,y')(a), K_a (y')). $
For example, take independent choices at all the different inputs. At zero denominators use any branch, since its contribution vanishes. The term for $a$ is exactly the expected residual bilinear form at $H_a,K_a$ for the responses
$ x' |-> f_(-i)(S(x'),x'), quad y' |-> g_(-i)(T(y'),y'), $
where the subscript deletes the removed output. This follows by multiplying the two branch probabilities by $H_a (x')K_a (y')$. A single branch determines the _whole_ residual output on each side. In particular no independence of output bits was used.

Choosing $S$ can splice entries of different original tables. But every residual entry still avoids all its forbidden vertices, so the induction applies to each fixed pair of sampled functions. The Gram bound gives $sum_a norm(H_a)^2 <= C_i norm(h)^2$ by summing the two-column quadratic form over $x'$, and likewise on the right. The residual bound times $sum_a norm(H_a) norm(K_a)$ is therefore at most $product_j C_j$ times $norm(h) norm(k)$ by Cauchy–Schwarz.

The adjacent matrix $A$ is $M$ with its rows exchanged. With $u=(q,1)^⊤ /sqrt(1+q^2)$ we have $A v=mu u$ and $A^⊤ u=mu v$. Thus any certificate covering an adjacent pair costs at least $mu$:
$ mu=u^⊤ A v <= ⟨ F_i u,F_(i+1) v ⟩ <= norm(F_i u) norm(F_(i+1) v) <= C. $

= A sharp certificate after one vertex is removed

A grounding witness forbids the vertex carrying the wrong answer there. Ignore any further restrictions. Rotate the numbering so that the missing vertex is 7, interchanging the roles of the players if needed. The allowed tables are $D_0,dots,D_4$ and the wraparound table $D_6=(6,0)$. We construct a cap of $mu$ for these six tables.

*The path.* Write $T=A/mu$. Construct pairs $G_i=[l_i thin r_i]$ of nonnegative orthonormal columns for $0<=i<=4$, with $G_i^⊤ G_j=T^(j-i)$ for $i<j$. Start with two coordinate vectors. The last pair has disjoint column supports by nonnegativity. At a coordinate in the support of column $a$ of the last pair, replace that coordinate in _every_ existing vector by two copies indexed by $b=0,1$, multiplying the old component by
$ sqrt(T_(a b) v_b/u_a). $
This is an isometry because $T v=u$. In copy $b$ put the old, unsplit component of column $a$ times $sqrt(T_(a b) u_a/v_b)$ in new column $b$, and zero in the other. Outside both supports leave the old coordinates unchanged and use zeros for the new pair. Each new column has squared norm $sum_a T_(a b) u_a/v_b=1$ since $T^⊤ u=v$. The new supports are disjoint. The product of the two splitting factors is $T_(a b)$, so each earlier cross matrix with the last pair is multiplied on the right by $T$ to give its cross matrix with the new pair. All denominators stay positive even at zero tilt.

Take $F_i=sqrt(mu) G_i$. The adjacent products are $A$; the only other forward odd distance along the path is three. With $D=mu^2$,
$ mu T^3=1/D mat(1+3z,3z+z^2;3+z,1+3z), quad 2+2z<=D<=3+z. $
Indeed $mu >= (3+z)/2$ by the constant-vector Rayleigh quotient of $M$, and its square exceeds or equals $2+2z$ by $(1-z)^2/4$. The characteristic equation gives $D=(1+z)mu+1-z<=3+z$. Thus $3+z>=D$ and $1+3z>=3z+z^2>=z D$, as required for $B$.

*The last table.* Put
$ F_6=1/sqrt(mu) [z l_3+r_3 quad l_1+z r_1]. $
The second column, for vertex 0, has products $(1,z)$ with table 1 and $(1,z) T^2=frac((1+3z,3z+z^2),D)$ with table 3. The first column, for 6, has products $(z,1)$ with table 3 and $frac((3z+z^2,1+3z),D)$ with table 1, by multiplying $T^2 (z,1)^⊤$. These cover the wins $0$–$1$ and $6$–$5$ and all required losses. The Gram diagonal is $(1+z^2)/mu$ on each entry and the off-diagonal is $frac((1,z) T^2 (z,1)^⊤,mu)=frac(4z(1+z),mu^3)$. Their sum, the larger eigenvalue, is at most $mu$ because
$ D(D-1-z^2)-4z(1+z) >= (2+2z)(1+2z-z^2)-4z(1+z)=2(1+z)(1-z^2)>=0. $
This proves the grounded norm upper bound. The constant zero strategy is grounded on both sides and gives equality.

= When all eight tables fit at the sharp cap

*Necessity.* Suppose a cap $mu$ is attained and $z<1$. On each adjacent edge all inequalities in the singular-vector test are equalities. Since every $u_r v_s$ is positive, the cross matrix must be exactly $A$. The two tested images have equal norm $sqrt(mu)$ and coincide by equality in Cauchy–Schwarz. At each table the positive semidefinite slack $mu I-F_i^⊤ F_i$ kills both $u$ and $v$: its quadratic form vanishes on them by the two incident edges, and diagonalizing proves the kernel assertion. They span since $q<1$. Consequently
$ F_i^⊤ F_i=mu I, quad q L_i+R_i=L_(i+1)+q R_(i+1). $
Fix one common coordinate which is nonzero somewhere. There is exactly one positive column there per table: at most one by nonnegativity and orthogonality, and at least one by propagation around the cycle. Let its index be $w_i in {0,1}$ and its amplitude $a_i$. The ratios $a_(i+1)/a_i$ for consecutive bits $00,01,10,11$ are $q,1,1,1/q$. Their product is one, forcing equal numbers of $00$ and $11$ transitions. The numbers of $01$ and $10$ coincide by cyclicity. Thus four bits are zero and four are one.

Pair each $10$ transition with the next $01$, bounding a run of $j<=4$ zeros. The product of amplitudes on the latter transition is $q^(2(j-1))$ times the product on the former, hence at least $q^6$ times as large. Sum over runs and coordinates. The adjacent cross matrices are exactly $A$, giving $8z>=8q^6$. Since
$ z-q^6=(1-q^2)/q (q+q^3+q^5-1), $
this requires $z>=z_ast$.

*Sufficiency.* A cyclic word $w$ with amplitudes $a$ gives eight common coordinates by the rule
$ (F_i)_(j r)=a_(i+j) bold(1)_(w_(i+j)=r), quad 0<=j<8. $
The columns are disjoint. At displacement $s$ entry $r,t$ of a cross product is $sum_(h:w_h=r, w_(h+s)=t) a_h a_(h+s)$, a sum rather than an average. Use the two words
$ U="00001111": quad (1,q,q^2,q^3,q^3,q^2,q,1), $
$ V="00100111": quad (1,q,q,q,q^2,q^2,q,1). $
Here are the squared norms of either column and the sums over the eight starts, listing entries in order $00,01,10,11$. Write $a=q+q^3+q^5$ and $b=q+q^3$ in this table.
#align(center)[#table(columns: 4, align: center, stroke: none, inset: (x: 6pt, y: 4pt),
  table.hline(stroke: 0.5pt), [Word], [Squared norm], [Distance 1], [Distance 3], table.hline(stroke: 0.35pt),
  [$U$], [$1+q^2+q^4+q^6$], [$(a,q^6,1,a)$], [$(q^3,3q^4,3q^2,q^3)$],
  [$V$], [$(1+q^2)^2$], [$(b,q^2+q^4,1+q^2,b)$], [$(b,2q^2,2q^2,b)$], table.hline(stroke: 0.5pt),
)]
For example at distance three in $U$, starts 1, 2 and 3 contribute $q^4$ each to $01$, starts 5, 6 and 7 contribute $q^2$ each to $10$, and the remaining two starts give the diagonal.

Stack the two sets of columns on disjoint coordinates, multiplying them respectively by $sqrt(t)$ and $sqrt(s)$ with
$ t=(1-q)/(q^3+q^5), quad s=(1-t)/(1+q^2). $
Here $0<=t<=1$ since $q>=q_ast$. The Gram diagonal is $1+q^2+t(q^4+q^6)=1+q$. The adjacent $10$ is $t+s(1+q^2)=1$, both diagonal entries are $q+t(q^3+q^5)=1$, and $01$ is $q^2-t(q^2-q^6)=z$. At distance three each entry except $10$ in either row dominates that row's adjacent $01$ since $0<q<=1$. For $10$ substitution gives
$ 3t q^2+2s q^2-1=((1-q)^2(1+2q^2+q^3))/(q(1+q^2)^2)>=0. $
The reverse products are transposes. This proves the sharp cap, including $q=1$, and hence the unrestricted norm equality on $[z_ast,1]$ by the removal lemma and the zero strategy.

= The optimal certificate below the cutoff

We compute the full-cycle infimum, including a dual inequality for _arbitrary_ nonnegative columns. In particular, nonattainment cannot circumvent the necessity argument. These are statements about the defined certificate only.

*Parameters.* Let $X_0>2$ solve $b_0+b_0 c_0+c_0 d_0=1$ with
$ c_0=1/(X_0^2-2), quad b_0=(1+c_0)/X_0, quad d_0=c_0/X_0. $
The left side decreases strictly from a value above one at 2 to zero. Clearing the positive denominator gives $(X^2-1)^2+1-X(X^2-2)^2=0$, with signs $+,-$ at $2.12093713365015$ and $2.12093713365016$, respectively. For $0<=z<=z_ast$ set $d=max(d_0,sqrt(z))$. Determine $X>2,b,c$ by
$ b=(X+d)/(X^2-1), quad c=(1+X d)/(X^2-1), quad b+b c+c d=1. $
For fixed $d$ the last left side decreases strictly in $X$ (each of $b,c$ does), and it increases strictly in $d$ at fixed $X$. The equations $X b=1+c$ and $X c=b+d$ give the displayed fractions. For $d=d_0$ they hold at $X_0,b_0,c_0$. For $d=q_ast^3$ they hold at $X_ast=q_ast+1/q_ast$, $b=q_ast$, $c=q_ast^2$, and the last equation is the defining equation of $q_ast$. Thus there is a unique solution throughout, increasing in $X$ as $d$ increases. The rational bounds above give
$ 2.12<X<=X_ast<2.21, quad 0.18<d<=q_ast^3<0.26, quad b>0.61, quad c>0.35; $
indeed $b$ decreases in $X$ and increases in $d$, so $b>(2.21+0.18)/(2.21^2-1)>0.61$. Also $c>(1+2.12 dot 0.18)/(2.21^2-1)>0.35$.

*Proposition.* In this interval $C(z)=1+b^2+c^2+d^2$. In particular the cap is constant up to $z=d_0^2$. Substitution of the two rational bounds on $X_0$ into the decreasing expressions for $b_0,c_0,d_0$ gives
$ 0.03561470<d_0^2<0.03561471, quad 0.81584899<C(0)/2<0.81584900. $
Thus $R_n (0) <= (C(0)/2)^n$ unconditionally by this method; this is weaker than the unrestricted bound stated by Ambainis.

_Construction._ Rotate $00001111$ with amplitudes $(1,b,c,d,d,c,b,1)$ as before. The Gram is the asserted scalar times $I$. The products at distances one and three are
$ (b+b c+c d,d^2,1,b+b c+c d), quad (d,2 b d+c^2,2c+b^2,d). $
They suffice since $d>=d^2>=z$, $2b>d$, and $2c+b^2>2 dot 0.35+0.61^2>1$.

_Dual inequality._ Put $h=X-b$ and $k=X-c/d$. We have $h>0$ since $b<=1$ by its defining sum. Also $k=0$ at $d=d_0$, so $k(d^2-z)=0$. As $d$ increases, $k=X-(1/d+X)/(X^2-1)$ increases: the subtracted fraction decreases in each variable. At the upper endpoint $k=q_ast$. Write $r+1/r=X$ with $0<r<1$. Since $X<=X_ast$, we have $0<=k<=q_ast<=r$.

Give the edges $00,01,10,11$ weights $1,k,h,1$, respectively, denoted by $w_(s t)$. For every cyclic binary word $epsilon$ of length eight and nonnegative amplitudes $a_i$ we claim
$ 2 sum_(i=0)^7 w_(epsilon_i epsilon_(i+1)) a_i a_(i+1) <= X sum_(i=0)^7 a_i^2. $ <word>
For a constant word use $2u v<=u^2+v^2$ and $X>2$. Otherwise cut every $01$ edge, replacing $2k u v$ by $k(u^2+v^2)$. Each resulting path consists of $m$ ones followed by $l$ zeros, with $m,l>=1$ and $m+l<=8$. It has a central edge of weight $h$, all other edges of weight one, and a charge $k$ at each outer endpoint.

Subtract this charged path form from $X$ times its sum of squares. Eliminate from both outer ends toward the central edge, using $g u^2-2u v=g(u-v/g)^2-v^2/g$. The pivots from either end are
$ g_1=X-k, quad g_(j+1)=X-1/g_j. $
They are positive and nonincreasing: $g_1>=1/r$, and for $g>=1/r$ the increasing map $X-1/g$ takes values at least $1/r$ and at most $g$, the latter by $(g-r)(g-1/r)>=0$. Moreover $g_(j+1)/g_j=(X g_j-1)/g_j^2$ is nondecreasing in $j$, since its derivative as a function of $g_j$ is $(2-X g_j)/g_j^3<0$. Thus $g_m g_l>=g_4^2$: extending lengths to sum eight can only lower the product, and moving one step from the longer to the shorter when they differ by at least two cannot increase it, by the ratio inequality.

Now $g_1=c/d$, $g_2=b/c$, $g_3=1/b$, $g_4=h$ by $X c=b+d$ and $X b=1+c$. The remaining two-by-two matrix has diagonal $g_m,g_l$ and off-diagonal $-h$. Its determinant is nonnegative, proving the word inequality.

_To test an arbitrary certificate_ of cap $C'$, fix a common coordinate and write $a_i$ for the sum of the two components of $L_i,R_i$ there. Choose bits $epsilon_i$ independently with probabilities proportional to those two components, arbitrarily if $a_i=0$. Average the word inequality and sum over common coordinates. Independence turns each edge term into twice the weighted sum of the four adjacent cross entries, at least $2(2+k z+h)$ per edge. On the right, each table contributes $X norm(L_i+R_i)^2<=2X C'$ by the Gram test on $(1,1)$. Thus
$ C' >= (2+h+k z)/X=1+b^2+c^2+d^2. $
For the equality, multiply the last expression by $X$ and use $X=h+b$, $X b=1+c$, $X c=b+d$, $X d=c+k d$. The result is $h+2(b+b c+c d)+k d^2=h+2+k z$. This proves the proposition without any disjointness or symmetry assumption on the tested certificate. Together with the preceding section it proves $C(z)=mu(z)$ exactly for $z>=z_ast$.

= A finite lower bound by shared centers

Fix integers $0<=ell<=k<=n$ with $2k-ell<=n$. Choose a shared uniform random ordering of all binary $n$-strings. Each player takes the first center at Hamming distance $k$ from their own input. If their centers are $a,b$, they output $x a$ and $(1-y)b$, using coordinatewise products. Alice answers zero at question zero and Bob answers zero at question one, irrespective of the centers. When both centers equal $c$, the loss vector is
$ x y ⊕ x c ⊕ (1-y)c=(x ⊕ c)(y ⊕ c), $
by expansion over the bits.

For fixed $c$, take error strings $e,f$ of weight $k$ each, overlapping in exactly $ell$ positions. The inputs $x=c ⊕ e$, $y=c ⊕ f$ both select $c$ if it comes first in the union of their two spheres, an event of probability at least $1/(2 binom(n,k))$. For fixed inputs, different common centers are disjoint events, and the inputs and center determine the errors. There are $2^n binom(n,k) binom(k,ell) binom(n-k,k-ell)$ triples: choose the center, the first support, then the overlap and the remainder of the second support. Divide by $4^n$ and average over the orderings. Some fixed ordering therefore gives
$ Pr[L=ell] >= 2^(-n-1) binom(k,ell) binom(n-k,k-ell). $

*Choosing the sphere.* Fix any tilt, including zero or one. Take $k=floor(n delta)$ and $ell=floor(n m(z))$. Put $p=z/mu$, $r=q/mu$. Then $0<=p,r<=1/2$ since $z<=q<=1$, and
$ 1-p=1/(q mu), quad 1-r=1/mu, quad m=delta p, quad delta-m=(1-delta)r. $
In particular $ell<=k<=n/2$. Write $B_(N,s)(j)=binom(N,j)s^j (1-s)^(N-j)$. Direct multiplication cancels the powers of $q$ and gives
$ mu^(-n) z^ell binom(k,ell) binom(n-k,k-ell)=B_(k,p)(ell) B_(n-k,r)(k-ell). $

*Pricing the rounding.* For $0<=s<=1/2$, a mode of this binomial is $j=floor((N+1)s)$ by the ratio of successive masses (at $s=0$ the mass is all at zero). Its mass is at least $1/(4 sqrt(N+1))$: the variance is at most $N/4$, so at least $3/4$ of the mass lies within $sqrt(N+1)$ of the mean by Chebyshev, on at most $3 sqrt(N+1)$ integers. If $j>=1$, its left neighbor has relative mass
$ (j(1-s))/((N-j+1)s) >= j/(2(j+1)) >= 1/4, $
since $(N+1)s<j+1$. For $s=r$ a valid right neighbor has relative mass $(N-j)q/(j+1)>=1/6$. Indeed $q>1/2$, and $N-j>=max(1,j-1)>=(j+1)/3$ by validity and $2j<=N+1$.

Write $alpha=n delta-k$ and $beta=n m-ell$, both in $[0,1)$. The first required count $ell=floor((k+alpha)p)$ is its mode or one below; if $p=0$ it is zero. For the second,
$ (n-k+1)r-(k-ell)=r+(1+r)alpha-beta in (-1,2), $
so its count is within one of its mode. The two masses are therefore at least $1/(16 sqrt(k+1))$ and $1/(24 sqrt(n-k+1))$. Combining with the center count yields
$ z^ell Pr[L=ell] >= (mu/2)^n/(768 sqrt((k+1)(n-k+1))) >= (mu/2)^n/(768(n+1)). $
This proves the finite bound without a coding limit, including when one of the binomials has zero trials.

= Passing to rates

Differentiating $z=1+q-1/q$ gives $mu'(z)=delta$. Both $delta$ and $z/mu$ increase strictly, the latter because $mu-z delta>0$. Thus $m$ increases continuously from zero to $1/4$. The derivative of $ln(mu(z)/(2z^tau))$ with respect to $ln z$ is $m(z)-tau$, giving the asserted minimizer and endpoint values. For $0<tau<1/4$ the corresponding $q$ is equivalently the unique root in $(1/phi,1)$ of
$ (1-tau)(q^3+q^2)-(1+tau)q-tau=0, $
by substitution in $m(z)=tau$.

The finite lower bound and the all-ones test give the moment root wherever the sharp norm holds. For $tau=m(z)$ at any such positive tilt, use that same $z$ for both probability bounds at $ell=floor(n tau)$. Since $ell/n -> tau$ and $(768(n+1))^(1/n) -> 1$, the roots converge to $F(tau)$. The maximum probability of exactly $floor(n tau)$ losses has the same root limit for these $tau<=1/4$. In particular at $tau_ast$ there is no need to optimize at the smaller rounded loss fraction. At $tau>=1/4$ use the lower bound at $z=1$, and the upper bound one. At zero use the grounded norm and the zero-tilt construction.

For any strategy with at most $e$ ungrounded sites the removal argument gives
$ norm(W_z) <= mu^(n-e) C(z)^e, $
since $C(z)>=mu$. Hence a prescribed budget $e_n=o(n)$ changes the upper roots by a factor tending to one. Conversely a fixed multiplicative improvement in a moment or threshold root over the grounded rate requires a positive fraction of exceptions along the improving subsequence: at the minimizing tilt (zero for zero losses) the extra factor is at most $(C(z)/mu)^(e/n)$, with $C(z)<=2$ by using identical unit columns. There is no such conclusion about other subsequences.

For completeness the unrestricted moment and threshold roots exist even where the bounds do not match. Concatenating independent blocks multiplies moments and gives at least the product of threshold probabilities, since the two floors sum to at most the combined floor. For either optimum $a_n$, write $n=j d+r$, $0<=r<d$. Then $a_n>=a_d^j a_r$ with $a_0=1$ and all $a_r>0$ by the constant strategy. Taking lower limits of roots and then the supremum over $d$ gives the root limit $sup_d a_d^(1/d)$. In particular for all tilts and all $tau>=0$ we have
$ mu(z)/2 <= lim_(n->infinity) P_n (z)^(1/n) <= C(z)/2, $
$ F(tau) <= lim_(n->infinity) R_n (tau)^(1/n) <= inf_(0<s<=1) C(s)/(2s^tau). $
The zero-loss upper bound also follows directly at tilt zero. Below the cutoffs we have not shown the upper or lower endpoints to be the unrestricted answers.

= What a finite norm improvement would imply

A failure of the local certificate is different from a strict excess in a strategy matrix. To make the distinction precise, for all $0<=z<=1$,
$ lim_(n->infinity) P_n (z)^(1/n) = sup_(d>=1) (frac(S_d (z),2^d))^(1/d). $
The all-ones test proves the upper bound. Here is a finite converse using the same ordering rule.

Take a $d$-site matrix $W$, put $N=2^d$, and let $D$ be the maximum of $sum_(i in U,j in V) W_(i j)/sqrt(abs(U) abs(V))$ over nonempty row and column sets. For any nonnegative unit vector $h$ sort its entries in decreasing order $h_1>=dots>=h_N$, append $h_(N+1)=0$, and expand it as a sum of indicators of the first $i$ entries with coefficients $h_i-h_(i+1)$. The sum of coefficients times the respective square roots of set sizes satisfies
$ sum_(i=1)^N (h_i-h_(i+1)) sqrt(i) = sum_(i=1)^N h_i (sqrt(i)-sqrt(i-1)) <= sqrt(1+ln N), $
by Cauchy–Schwarz and $(sqrt(i)-sqrt(i-1))^2<=1/i$, summing by integral comparison. Expanding both unit test vectors this way gives $norm(W)<=D(1+ln N)$.

Use the maximizing $U,V$ and play two blocks, with the players interchanged in the second, so the base matrix is $W ⊗ W^⊤$. Share a uniform ordering of pairs $(A,B)$ of $2d$-bit shifts. Alice takes the first pair with $x ⊕ A in U times V$ and Bob the first with $y ⊕ B in V times U$. Each candidate set has size $N^2 abs(U) abs(V)$. They use the base responses at their shifted questions, adding $x B ⊕ A B$ to Alice's answer and $A y$ to Bob's, using each player's own selected pair. On agreement the losses are precisely those of the shifted game because $(x ⊕ A)(y ⊕ B)=x y ⊕ x B ⊕ A y ⊕ A B$.

Each common candidate is selected with probability at least $1/(2N^2 abs(U) abs(V))$. For a fixed shift pair, summing its payoff over the eligible inputs gives $(sum_(i in U,j in V) W_(i j))^2$ by translation. The $N^4$ choices of pair cancel the $N^4$ input normalization. Since agreement events for distinct pairs are disjoint and the remaining payoffs nonnegative, some ordering gives
$ P_(2d)(z) >= D^2/(2N^2) >= (norm(W)/N)^2/(2(1+ln N)^2). $
Apply this to $j$ independent copies of $W$ as a single block of length $j d$, of norm $norm(W)^j$ by tensoring singular bases. Taking $2j d$th roots and sending $j$ to infinity proves the converse. Thus any actual finite block with norm greater than $mu(z)^d$ would raise the unrestricted moment rate. The strict one-site certificate gap alone supplies no such block.

#heading(numbering: none)[Formal verification: partial]

The Lean files use the parameters $q$ and $z=1+q-1/q$. Under $q+q^3+q^5>=1$ and $q<=1$, `CHSH.highTilt_cycle` constructs the nonnegative vectors of Section 4 in sixteen coordinates. `highTilt_local` indexes them by ordinary question bits. `QuestionCertificate.tensor` proves the upper bound for arbitrary functions of the entire local word: it chooses a best whole residual answer on one side and then the other, instead of averaging over the choices. `highTilt_sharp` bounds the squared output norm for every real input vector and proves equality for a nonzero vector with zero answers. `highTilt_moment` and `highTilt_threshold` give the finite moment and integer-budget upper bounds.

For the lower bound, `sphere_lower_bound` proves the deterministic two-sided grounding and the exact binomial count in Section 6. The binomial probability estimates giving the factor $768(n+1)$, the root limits, the general grounded upper bound, the necessity and low-tilt optimality arguments, and the block converse are not formalized here.
