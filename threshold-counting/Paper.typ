#set document(title: "Deterministic additive counting for polynomial thresholds")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 1): it => { counter(math.equation).update(0); it }
#set math.equation(supplement: none)
#set math.equation(numbering: n => { let h = counter(heading).get().first(); "(" + str(h) + "." + str(n) + ")" })
#let avg = $bb(E)$
#let prob = math.op("Pr")
#let real = math.op("Re")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Deterministic additive counting for polynomial thresholds]

22 December 2026]

*Abstract.* For an explicit list of polynomial thresholds on a product space we construct a uniform empirical list approximating the joint law of all answers in total variation. For fixed degree, time is polynomial in the input size, reciprocal error and product of the bit widths of the integer scores. Thus even a growing number of comparisons is possible at small magnitudes. We first compress products of local contractions by comparing prefixes under a common independent continuation. We then pack several Fourier progressions into the digits of one integer, paying only once for the desired precision. The argument treats ties exactly and extends to independent standard Gaussians by controlling both conventions for cumulative probabilities. For many separate families one list suffices with logarithmic dependence of its length on the number of families, without multiplying their width bounds. Given a mean estimator for bounded-read parity rotations, we also allow long parity summands together with local terms. Independently, a signed expansion over independent rows gives a margin-free counting algorithm for two layers of thresholds with a supplied low-rank plus row-sparse bottom matrix.

= The counting problem

A polynomial can vanish on almost all of the cube. Even a single monomial in bits can do so, and a small perturbation of its constant term can change the answer there. Rather than approximate the distribution of the polynomial by a smooth law, we keep the exact lattice of possible values. Its period in our construction can be exponential in the input length; only logarithmically many frequency scales will be needed.

*Theorem 1 (finite counting).* Let $X$ consist of $v$ independent uniform signs, or independent uniform bits. Given an explicit monomial list for $P$ of degree at most $d$, a threshold $a$ and $0<epsilon<=1$, one can deterministically estimate
$ prob[P(X)>=a] quad "to additive error" quad epsilon quad "in" quad (L+1\/epsilon)^(O(2^d)) quad "bit operations". $
All coefficients, thresholds and tolerances are rationals given by binary integers with positive denominators. Here $L$ is the full encoding length plus $v+2$, including the tolerance. The answer is a rational in $[0,1]$. The degree parameter can be the maximum support size after reducing exponents by parity for signs or positive exponents to one for bits.

More generally, allow sums of explicit rational tables of scope at most $d$ under any product of finite rational laws, charging the tables and laws to $L$. For $k>=1$ comparisons in either model, subtract each threshold and clear denominators within that score. Let $U_i$ bound the absolute value of integer score $S_i$, for example the sum of the maximum absolute values of its local summands. Put $b_i=min {b in bb(N):b>=2, 2^b>2U_i}$ and $B=product_i b_i$. The algorithm constructs one uniform list of supported words such that the empirical law of the $k$ answers is within $epsilon$ in total variation of their true law. Its bit cost is
$ (L+1\/epsilon+B)^(O(2^d)). $
Thus every Boolean combination may be evaluated afterwards to additive error $epsilon$ on the same list. The bound excludes the cost of reading that subsequent query. Constants in the exponent are absolute. There is no relative-error guarantee and no common list for a different family of polynomials. For polynomially bounded integer scores and fixed degree this is polynomial in $L+1\/epsilon$ even for $k=O(log L\/log log L)$; for bounded integer scores one can take $k=O(log L)$.

*Theorem 2 (Gaussian counting).* For $v$ independent standard Gaussian coordinates, $k$ explicit polynomial comparisons of total real degree at most $d$ and a Boolean table as above, deterministic additive estimation takes bit time polynomial in $L$ and $1\/epsilon$ for each fixed $k,d$.

*Context.* #link("https://www.pure.ed.ac.uk/ws/portalfiles/portal/19352407/De_Diakonikolas_ET_AL_2014_Deterministic_Approximate_Counting_for_Juntas_of_Degree_2_Polynomial_Threshold_Functions.pdf#page=3")[De, Diakonikolas and Servedio] formulate the polynomial dependence on dimension and inverse error for constant degree on the sign cube. Theorem 1 gives this dependence for explicitly encoded rational inputs, charging their actual bit lengths. Compare the separate dependence on degree and error in #link("https://arxiv.org/abs/1311.7178")[De and Servedio] and the error-dependent exponent of dimension in #link("https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2021.37")[Servedio and Tan, Theorem 2]. For a single Gaussian quadratic, polynomial dependence was already obtained by #link("https://arxiv.org/abs/1311.7105")[De, Diakonikolas and Servedio]. The Gaussian generator of #link("https://arxiv.org/abs/2504.10904")[Yao and Zhao] addresses the different requirement of fooling combinations without seeing the polynomials. Some growing families are also covered in earlier work, including #link("https://arxiv.org/pdf/1311.7115#page=2")[De, Diakonikolas and Servedio] for quadratic thresholds and #link("https://www1.cs.columbia.edu/~rocco/papers/ccc19.html")[Chattopadhyay, De and Servedio] for halfspaces. The distinction here is the joint dependence on score widths and reciprocal accuracy for arbitrary fixed degree. These comparisons are not a claim of priority.

= One list for many local products

Call the set of coordinates read by a factor its _scope_. A contraction is a complex number of modulus at most one. A complex rational has rational real and imaginary parts.

*Theorem 3 (simultaneous empirical compression).* On an explicit product of $v$ finite rational laws let $F^1,dots,F^H$, $H>=1$, each be a product of tables of complex rational contractions of scope size at most $d$. For rational $0<rho<=1$ one can find a nonempty list $D$ of supported words, allowing repetitions, with
$ |D|<=ceil((4H max(1,v)^2)/rho^2), quad abs(1/|D| sum_(x in D) F^u(x)-avg F^u(X))<=rho quad (1<=u<=H). $
With $N>=2$ charging the full input including $v$ and precision, the deterministic bit cost is $(N+1\/rho)^(O(2^d))$. Empty products are one; constants, repeated factors and zeros are allowed.

*Selection rule.* We first give the numerical step. For exact inner products this is the positive-weight case of #link("https://arxiv.org/abs/2611.41741")[Yin and Zhang, Section 2.2, Algorithm 1 and Proposition 4]. Suppose vectors $V_p$ in a real Hilbert space have norm at most one, weights $w_p$ form a finite probability vector, and $U=sum_p w_p V_p$. We know a table $tilde(K)$ within $gamma$ entrywise of $K_(p q)=⟨V_p,V_q⟩$. Before choice $j$ of $m$ let $c_p$ count previous selections and set $R_(j-1)=sum_p c_p V_p-(j-1)U$. Choose $q$ minimizing
$ 2 sum_p (c_p-j w_p) tilde(K)_(p q)+tilde(K)_(q q), $ <score>
using list order to break ties and permitting reuse. With the true table this is the increase in squared residual norm on adding $V_q-U$, up to a term independent of $q$: expand $norm(R_(j-1)+V_q-U)^2-norm(R_(j-1))^2$. The weighted average increase is $sum_q w_q norm(V_q)^2-norm(U)^2<=1$. Since $sum_p abs(c_p-j w_p)<=2j-1$, each score changes by at most $(4j-1)gamma$. Comparing the selected score to the weighted average costs at most twice this. Summing the resulting increases from $R_0=0$ gives
$ norm(R_m/m)^2 <= 1/m + 4(1+1/m)gamma <= 1/m + 8 gamma. $ <selection>
No positivity property of the approximate matrix is needed.

*Proof of Theorem 3.* Delete zero-mass symbols. For $v=0$ use the empty word; for $d=0$ any supported word suffices. Otherwise put
$ m=ceil((4H v^2)/rho^2), quad gamma=rho^2/(16H v^2). $
Start with $m$ copies of the empty prefix. At coordinate $i$, extend every retained occurrence by each supported symbol. A candidate occurrence $p$ has weight $w_p=prob[X_i=p_i]\/m$. These weights sum to one.

Write $y$ for the unread coordinates with their original independent law. Factor each test as
$ F^u(p,y)=f_p^u(y) g^u(y), $
putting all factors wholly on unread coordinates, including constants, in $g^u$. Every other factor has lost at least one coordinate upon restriction to $p$. Use $V_p=(f_p^u)_u$ with the real inner product
$ K_(p q)=1/H sum_(u=1)^H real avg_y [f_p^u(y) overline(f_q^u(y))]. $
This is the real inner product on the direct sum of complex $L^2$ spaces with uniform component weights. The vectors have norm at most one. For each pair and component, concatenate the restricted factors for $p$ and the conjugated restricted factors for $q$. Do not form a table on their union. The resulting single test has arity at most $d-1$. Recursively construct a list at tolerance $gamma$ for that test and compute its exact empirical mean. Averaging real parts gives entrywise error at most $gamma$; reflect one triangle to obtain the other.

Retain the $m$ prefixes selected by @score, not the recursive suffix lists. By @selection the squared norm of the change in mean vector is at most $rho^2\/(H v^2)$. Each component therefore changes by at most $rho\/v$ in complex $L^2$. Multiplying the change by the omitted $g^u$ and taking expectation costs at most $rho\/v$ in modulus by Cauchy–Schwarz. Omitting this common function before computing the inner products is what made the recursive decrease possible.

The weighted candidates followed by an independent suffix have exactly the previous uniform prefix list's law with an independent continuation. Thus each selection changes every full test expectation by at most $rho\/v$. Telescoping from the empty prefix to length $v$ proves the assertion, with support preserved at every extension.

*Bit cost.* Put $B=N+1\/rho$ and use binary logarithms. At depth $j$ let $rho_j$ be the current tolerance and $s_j=log(1\/rho_j)$. Each nonterminal call has at most $v$ coordinates and $H$ tests (only one below the root). Hence
$ s_(j+1)<=2s_j+log(16H v^2), quad s_j=O(2^j log B). $
Squaring numerator and denominator and multiplying the latter by the local integer factor uses $O(2^j(N+log(2H v)))$ bits for the tolerance. At most $2^j$ restricted or conjugated copies of each original factor occur. List length $m_j$ is $B^(O(2^j))$; there are at most $N m_j$ candidates per step and at most $v H(N m_j)^2$ child calls per node, counting fresh calls even for repeated data.

For each factor occurrence take the product of all entry denominators for both parts as common denominator. Multiplying these over occurrences gives one denominator for all word evaluations, of bit length polynomial in $2^j N$. Intermediate products are contractions, and summing over the list and dividing by its length adds only $O(1+log m_j)$ bits. Crucially a child returns a fresh empirical mean of its own test, not an expression involving its children's scores. Form each matrix entry and score from its operands using products of denominators, recomputing from integer multiplicities rather than past score fractions. Exact comparisons by cross multiplication and all nonrecursive work then cost at most $B^(C 2^j)$ per node for an absolute $C$, increasing it to cover branching as well. Multiplying these bounds along levels and summing over depths gives the stated cost since $sum_(j=0)^d 2^j<2^(d+1)$. $square$

= Short averages on integer progressions

Write $e(t)=exp(2 pi upright(i) t)$, where $upright(i)^2=-1$. We need to replace a long average of phases by a short one without knowing which score will occur. The following weighted version is related to #link("https://www.learningtheory.org/colt2010/papers/005akavia.pdf#page=3")[Akavia, Theorem 2(2)]. We give the construction to specify its uniformity and cost.

*Lemma 4.* Given integer $M>=1$ and rational $0<eta<1$, one can construct a rational probability list on $0,dots,M-1$ such that for every real $theta$ its average of $e(theta x)$ differs from the uniform average by at most $eta$ in modulus. Size and bit cost are polynomial in the input bit lengths and $1\/eta$.

*Proof.* Use the singleton for $M=1$. Otherwise put
$ xi=eta/(16(1+ceil(log M))), quad K=ceil((4 ceil(log(M+1)))/xi), quad Q=ceil(32/xi^2). $
For each of the first $K$ primes $p$, each $0<=j<p$ and each $0<=a<Q$, give weight $1\/(K p Q)$ to
$ (floor(M j/p)+a) mod M. $
The primes can be found by trial division up to $2u$ for $u=16(K+1)^2$. Indeed the largest binomial coefficient in row $2u$ is at least $4^u\/(2u+1)$. In the central coefficient the exponent of $p$ is the sum over $t>=1$ of $floor(2u\/p^t)-2 floor(u\/p^t)$ by counting multiples in factorials. Each summand is zero or one, so each prime contributes a power at most $2u$. Thus at least $(2u-log(2u+1))\/log(2u)>=K$ primes occur, using $log(2u+1)<=u$ and $log(2u)<=5+2K$. Enumeration and reduction therefore have the asserted cost even for large binary $M$.

First consider the characters $e(r x\/M)$ for nonzero centered residues $|r|<=M\/2$. Reduction modulo $M$ does not affect them. When $|r|\/M>=xi\/32$, the independent uniform shift $a$ contributes a factor of modulus at most $1\/(2Q |r|\/M)<=xi\/2$, by geometric summation and $abs(sin(pi t))>=2|t|$ for $|t|<=1\/2$ by concavity on the positive half. Otherwise rounding $M j\/p$ down changes the phase by at most $2 pi xi\/32$. Before rounding, the average over $j$ vanishes unless $p$ divides $r$. At most $log M$ distinct primes divide $r$ since their product divides $|r|$. The resulting modulus is at most $xi\/4+2 pi xi\/32<xi$; the independent shift cannot increase it.

For general $theta$ expand $e(theta x)$ on the canonical representatives in these cyclic characters, including the constant. The coefficient at $r$ is $M^(-1) sum_(x=0)^(M-1) e((theta-r\/M)x)$; inversion follows since summing $e(r(x-y)\/M)$ over $r$ gives $M$ for equal residues and zero otherwise. With $D$ the distance of $theta-r\/M$ to the nearest integer, the coefficient has modulus at most $min(1,1\/(2M D))$, interpreted as one at zero. In each shell $ell<=M D<ell+1$ there are at most four grid points, from two arcs of one grid spacing. The sum of moduli is at most
$ 4+2 sum_(ell=1)^M 1/ell <= 16(1+ceil(log M)) $
by grouping dyadically. Only the nonconstant terms incur error, at most $xi$ each before weighting. This proves the lemma. A shift and dilation of the progression merely multiply the phase by a constant contraction of modulus one and change $theta$. $square$

= Packing the frequency scales of several thresholds

Subtract each threshold and clear denominators using a common positive multiple separately for each score. The product of the displayed denominators suffices. Each resulting local integer has $O(L)$ bits with this choice. A smaller common denominator can be advantageous, especially on a uniform grid. Use the local absolute sums for $U_i$ unless a sharper bound is supplied. The corresponding $b_i$ are $O(L)$. We use normalized transforms on cyclic groups.

*Lemma 5 (one joint panel).* Let $P=product_i (2b_i-1)$ and $Q=product_i (16 b_i)$. In time polynomial in $L+B+1\/epsilon$, construct a list of products of local phases independent of the requested set of output patterns. For every such set the indicator of membership has, on every input, an approximation by a complex linear combination of these products with uniform error at most $epsilon\/8$ and sum of coefficient moduli at most $P$. The coefficients need not be computed.

*Proof.* For one score, write $M=2^b$ for its period. Since $abs(S)<M\/2$, testing $S>=0$ is exactly membership of $S mod M$ in the first half of the period, including zero. By the geometric sum, the constant coefficient is $1\/2$, nonzero even frequencies vanish, and the odd coefficients are
$ c(r)=2/(M(1-e(-r\/M))). $
For the complementary answer keep the constant and negate every other coefficient. For $1<=z<=M\/2$ the same formula extended to real $z$ gives
$ abs(c(z))<=1/(2z), quad abs(c'(z))=pi/(M^2 sin^2(pi z\/M))<=1/z^2. $

*One digit.* Use one singleton block for zero. Group positive odd $r<M\/2$ by $R<=r<2R$ for $R=1,2,4,dots,2^(b-2)$, and use conjugate blocks for negative frequencies. A positive block has $m$ frequencies $r_j=r_0+2j$, $0<=j<m$. Its contribution is the uniform average of
$ g(j)=a_j e(r_j S\/M), quad a_j=m c(r_j). $
The coefficients satisfy $max_j abs(a_j)<=m\/(2R)<=1\/2$ and
$ abs(a_(m-1))+sum_(j=0)^(m-2) abs(a_(j+1)-a_j)<=1/2+m integral_R^(2R) z^(-2) dif z<=1. $
For every real twist $theta$, the normalized Fourier transform of $g(j)e(theta j)$ on $bb(Z)_m$ has sum of moduli at most $16 b$. Indeed write the sequence $a$ as a sum of prefix indicators with coefficients given by successive differences and the terminal value. Each modulated prefix of length $h$ has coefficient at frequency $u$ bounded by $min(h\/m,1\/(2m D_u))$, where $D_u$ is the distance of $theta+2S\/M-u\/m$ to the nearest integer, using the first bound at zero. The shell sum in Lemma 4 gives at most $16(1+ceil(log m))<=16b$. This also works for conjugates and the singleton constant block.

*Mixed radix.* Choose one block per score, giving one of $P$ boxes. Pack the digits into the integer $t=j_1+m_1 j_2+m_1 m_2 j_3+dots$ in $[0,D)$, $D=product_i m_i$. The product of digit functions has Fourier norm at most $Q$ on the single cyclic group $bb(Z)_D$. Indeed write $D=m D'$, $t=j+m t'$ with first digit length $m$, and frequency $u=v+D' a$ for $0<=v<D'$ and $0<=a<m$. If $G(t)=g(j)G'(t')$, then
$ hat(G)(u)=hat(G')(v) dot 1/m sum_(j=0)^(m-1) g(j) e((-v\/D-a\/m)j). $
Summing absolute values first over $a$ uses exactly the twisted bound; induction gives the product estimate. No coprimality is needed, and a digit of length one causes no loss.

*One accuracy charge.* Apply Lemma 4 on this packed interval at $eta=epsilon\/(8 dot 2^k P Q)$. Each nonconstant Fourier character changes mean by at most $eta$, hence the box average changes by at most $eta Q$. This holds for the product associated to any one pattern, since only signs of coefficients change. Sum over at most $2^k$ accepted patterns and $P$ boxes to incur at most $epsilon\/8$ total error. Each sampled digit tuple supplies one product of phases $product_i e(r_i S_i\/M_i)$ independent of the pattern. Its scalar multiplier before list weighting has modulus at most $2^(-k)$ for each pattern, so the absolute sum after combining patterns and weighting the list is at most one per box. This proves the bound $P$.

Every phase factors over the original local summands. Compute the digits by division and reduce all phase numerators modulo their periods. The packed modulus has at most $1+sum_i b_i$ bits. Since $2^k<=B$, $P<=B^2$ and $Q<=B^5$, all loops, coefficient-independent lists and inverse tolerances have the claimed cost. $square$

= From the panel to a distribution

*Proof of Theorem 1.* Write $s$ for the total number of summands across scores. Replace the individual phase factors by rational contractions within $nu=epsilon\/(8P(s+1))$: approximate within $nu\/4$ and divide by $1+nu\/4$. Telescoping products adds at most $P s nu<=epsilon\/8$ to the uniform error for each event. A monomial needs just its support and two possible product values. Restriction records a fixed sign or zero and removes pinned coordinates; conjugation preserves this form. Thus Theorem 3 applies without expanding each monomial to $2^d$ entries.

Apply Theorem 3 once to all resulting products at $rho=epsilon\/(4P)$. For any subset of the answer patterns, the two replacements of its indicator by the same expansion, under the true and empirical laws, cost at most $2 dot epsilon\/4$. Comparing the expansion costs at most $P rho$. Hence the difference is at most $3epsilon\/4$ for every subset simultaneously, which proves the total variation bound. Evaluate the original comparisons exactly on the list; no complex coefficients appear in the output. For a single comparison $B=O(L)$.

*Computing a phase.* For completeness, to reach modulus error $2^(-p)$ for a rational turn in $[0,1)$, compute $pi$ within $2^(-p-5)$ from
$ pi=16 arctan(1\/5)-4 arctan(1\/239). $
Twice applying the tangent doubling formula gives $tan(4 arctan(1\/5))=120\/119$; subtraction of $arctan(1\/239)$ gives tangent one in the first quadrant. Integrating the geometric expansion of $1\/(1+x^2)$ gives the alternating arctangent series, with error bounded by the first omitted term; $p+16$ terms each suffice. The angle changes by at most $2^(-p-4)$ and the phase by no more. For the approximate imaginary argument of modulus at most seven, use the exponential series through order $r-1$, $r=p+64$. Successive absolute tail terms have ratio at most one half, giving error at most
$ 2 dot 7^r\/r! <= 2(7 exp(1)\/r)^r <= 2^(1-r), $
where $r!>=(r\/exp(1))^r$ follows by integrating $ln x$. Powers, factorials and even products of all term denominators have polynomial bit length in $p$ and the input lengths. Choose $p$ by comparison of dyadic errors to the rational targets. Thus all steps, including table construction or two-value lookups, have the claimed bit cost. $square$


= Independent Gaussian coordinates

*Proof of Theorem 2.* Put
$ eta=epsilon/(64 max(1,v k d)), quad A=ceil(4/eta), quad m=16 A^3, quad Delta=(2A)/m=1/(8 A^2). $
Divide $[-A,A)$ into $m$ half-open cells with midpoints $x_j=(2j+1-m)A\/m$, starting at $j=0$. Put $g(x)=exp(-x^2\/2)$ and $p=16 A^2$. At a midpoint $x$ take the positive rational weight
$ a(x)=(1+u)^(-2p), quad u=x^2/(4p). $
Writing $b=1\/(1+u)$ and $c=exp(-u)$ gives $0<c<=b$ and $b-c<=b u^2$, by $exp(t)>=1+t$ at $t=u,-u$. Telescoping powers and using $(1+u)^p>=p u$ gives
$ 0<=a(x)-g(x)<=2p b^(2p) u^2<=2\/p=Delta. $
The zero case is exact. With $x=P\/m$ the weight is $(4p m^2\/(4p m^2+P^2))^(2p)$; numerator and denominator have $O(p log(A m+2))$ bits. Even using the product of all denominators, computing and normalizing the weights takes polynomial bit time in $1\/eta$ and the input lengths.

*Two cumulative bounds.* Let $Z=sqrt(2 pi)>1$. The Gaussian density is bounded by one, and $abs(g'(x))=|x| exp(-x^2\/2)<=1$. Thus on any union of cells the difference between Gaussian mass and the sum of the proxies $Delta a(x_j)\/Z$ is at most $m dot 2 Delta^2=1\/(2A)$. By the Gaussian second moment the omitted tails cost at most $1\/A^2$. In particular the sum of all proxies differs from one by at most $1\/(2A)+1\/A^2$. Dividing by that sum changes the mass of any subcollection by at most the same amount, since its normalized mass is at most one.

For either ray $[r,infinity)$ or $(r,infinity)$, take the cells whose midpoints lie in the ray. Within the mesh, disagreement with this union is confined to $[r-Delta,r+Delta]$. Adding the omitted tails and both preceding errors gives
$ 2 Delta+1\/A+2\/A^2<=4\/A<=eta. $
This includes a cut at an atom. The discrete and Gaussian laws themselves have total variation distance one.

*Replacing coordinates.* Fix all but one coordinate arbitrarily, allowing earlier replacements to have placed atoms. Each polynomial minus its threshold becomes a univariate polynomial of degree at most $d$. An identically zero slice gives a constant true comparison; other constant slices also have fixed answers. The remaining polynomials have at most $k d$ distinct real roots in union. The Boolean answer $h$ is constant between roots. Starting from its leftmost value, add at each root $r$ the two terms
$ (h_0-h_-)1_{x>=r}+(h_+-h_0)1_{x>r}, $
where $h_-,h_0,h_+$ are the left, point and right values. This represents $h$ exactly. For example, $-(x-r)^2>=0$ needs both terms, since a grid atom at $r$ can satisfy this test alone. Each coefficient has modulus at most one, and the two tail errors are at most $eta$ by the two cumulative bounds. Conditional error is at most $2k d eta$. Independence allows averaging over the unchanged coordinates; telescoping all replacements costs at most $2v k d eta<=epsilon\/32$. No roots need to be computed.

Finally tabulate each monomial on its at most $d$ distinct grid coordinates using the original real-domain powers, without Boolean reductions. Each table has at most $m^d$ entries of bit length polynomial in the coefficient lengths and $d log(A m+2)$. Since $m=O(eta^(-3))$, preparation is polynomial for fixed $k,d$. Apply Theorem 1 to these tables at accuracy $epsilon\/2$. The total error is at most $epsilon\/32+epsilon\/2<epsilon$, with the claimed bit cost. $square$

*Growing Gaussian combinations.* Suppose the sum of the absolute integer coefficients of each score after clearing, including the constant, is polynomial in $L$. The same empirical construction works for $k=O(log L\/log log L)$ and fixed $d$ in polynomial time in $L+1\/epsilon$. Indeed every midpoint is $(2j+1-m)A\/m$ with zero-based $j$. Clear each grid score by $m^d$, not by the product of denominators of its entries. Its magnitude is at most $(A m)^d$ times the original absolute coefficient sum. Hence $b_i=O_d(log L+log(1\/epsilon))$ with the growth constants fixed. For $a=log L$ and $x=ln(1\/epsilon)$, use
$ (a+x)^k<=2^k(a^k+(k\/exp(1))^k exp(x)), $
since $x^k exp(-x)$ is maximized at $k$. Thus $B$ is polynomial in $L+1\/epsilon$. The denominators of the grid probabilities are not score denominators. The replacement proof holds for every output event on the same grid, so one list again approximates the joint law in total variation.

= Recovering an exact parity sketch under a rank promise

*Theorem 4.* Let $f$ be the sign of one rational polynomial comparison on $n$ bits in the model of Theorem 1, and write $N=2^n$. Suppose some $X,Y subset.eq bb(F)_2^n$ have at least $delta N$ representations of each sum and the real matrix $(f(x+y))_(x in X,y in Y)$ has rank at most $r$. Given just the comparison and a rational $0<tau<=delta^2/(2r)$, one can deterministically find a minimum set of nonadaptive parity queries determining $f$, in bit time $(L+1\/tau)^(O(2^d))$. Here $L$ includes the encoding of $tau$. Neither set nor any matrix entries need be supplied. The output is a basis of query labels, not an enumerated answer table. The promise is not tested.

*Finding large coefficients.* Write $hat(f)(u)=avg_x f(x)(-1)^⟨u,x⟩$. For a length-$j$ prefix $u$ of a frequency, the sum of squared coefficients extending it equals
$ avg_(a,b,z) f(a,z) f(b,z) (-1)^⟨u,a+b⟩, $
with independent uniform $j$-bit strings $a,b$ and one common uniform suffix $z$. This is Parseval on the suffix after taking the prefix coefficient. Write $H=sum_(i:u_i=1)(a_i+b_i)$ as an integer. For each $0<=l<=2j$ use Theorem 1 for the two original comparisons together with $H>=l$ and $H>=l+1$. Estimate the signed contribution on $H=l$ by differencing the probabilities of the two product signs there and multiplying by $(-1)^l$. Total variation error $tau^2/(16(2j+1))$ per call more than suffices for total error $tau^2/4$. Degrees are at most $max(1,d)$ and there are only four scores of polynomial bit width.

Start from the empty prefix and keep each child estimated at least $3tau^2/4$. All coefficients of magnitude at least $tau$ survive. Every retained prefix has true mass at least $tau^2/2$, so there are at most $2/tau^2$ per level, and every final label is supported. This gives the claimed cost, including binary elimination. The zero-variable case needs no queries.

*Why no direction is missed.* For a shift $v$ put $h(x)=f(x)-f(x+v)$. Independently choose two uniform offsets $a,b$. Restrict rows to $u+a,u+b in X$ and columns to $w+a,w+b+v in Y$. Both translated tables then have rank at most $r$, and every entry is retained with probability at least $delta^2$. The restricted difference has operator norm at most the full norm $N max_u abs(hat(h)(u))$. Comparing expected squared Frobenius norm with rank times squared operator norm gives
$ delta^2 avg h^2 <= 2r max_u abs(hat(h)(u))^2. $
If $v$ is not a period, put $b=max_u abs(hat(h)(u))>0$. Since $h$ takes values in ${0,plus.minus 2}$, we have $b<=avg abs(h)=(avg h^2)/2$. Hence $b>=delta^2/r$. Thus some label $u$ has $⟨u,v⟩=1$ and $abs(hat(f)(u))>=tau$. Consequently the common kernel of the retained labels is exactly the period space. Every nonadaptive parity sketch must have kernel inside that space. A basis of the retained span is therefore optimal. More precisely, let $C$ have these basis rows, choose pivot columns $I$ and replace the basis by $B=C_I^(-1) C$. Insert the bits $B x$ in positions $I$ and set other bits to zero; this preserves $C x$. Thus the decoder is the original comparison with nonpivot variables pinned to zero, of no higher degree, with no expansion in the number of possible answers. #h(1fr) $square$

= One list for many separate joint laws

*Theorem 5.* Let $H>=1$ families of comparisons as in Theorem 1 use the same finite product space. Write $K=max_i 2^(k_i)$ for the largest number of answer patterns, $B_(max)$ for the largest width product in any _one_ family and $L_(max)$ for the largest input length of a family, including the common law and precision. Use a common scope bound $d$. There is a deterministic uniform list of
$ m=ceil(8(K+ceil(log_2 H))/epsilon^2) $
supported words, repetitions allowed, whose answer law in _each_ family separately has total variation error at most $epsilon$. The bit cost is
$ H^(O(1)) (L_(max)+B_(max)+1\/epsilon)^(O(2^d)). $
In particular no product of bit widths across families is charged. We make no guarantee for events mixing the answers of different families.

*Proof.* Put $tau=epsilon/(16(v+1))$ and $eta=epsilon/2$. Use Theorem 1 for each family under any required positive prefix of the product space, to obtain a rational probability law within total variation $tau$ of the corresponding conditional answer law. One can simply make the pinned coordinates deterministic in the input laws, retaining the same scores and widths. Let $mu_i$ be the estimated unconditional law. The rest of the proof works for any finite-output tests with such estimators and exact evaluation on a given word.

For every subset $S$ of the answer patterns of family $i$ imagine a weight $W_i(S)=product_(a in S) w_(i a)$, initially one. Write $Z=sum_(i,S) W_i(S)$. In each round first put
$ u_(i a)=w_(i a)/(1+eta mu_i(a)), quad U_i(S)=product_(a in S) u_(i a), quad Z'=sum_(i,S) U_i(S). $
Choose a word one coordinate at a time, always taking the first supported symbol minimizing the estimated conditional mean of the payoff
$ sum_(i,S) U_i(S) bold(1){y_i in S}, $
where $y_i$ is family $i$'s answer pattern. The true mean at the chosen child is at most the true mean at its parent plus $2 tau Z'$: all child estimates have error at most $tau Z'$, and the parent is an average of its children. The final payoff is thus at most $sum_(i,S) U_i(S) mu_i(S)+(2 v+1)tau Z'$.

Output the word and set $w_(i a)=u_(i a)(1+eta bold(1){y_i=a})$. For each event this multiplies its intermediate weight by exactly $1+eta bold(1){y_i in S}$. Since $product_(a in S)(1+eta mu_i(a))>=1+eta mu_i(S)$, the new total is at most $Z+eta(2v+1)tau Z'<=Z(1+eta(2v+1)tau)$. Conversely the final log weight of an event with empirical probability $p$ is at least $m eta(p-mu_i(S)-eta/2)$, using $ln(1+eta)>=eta-eta^2/2$. Initially the total is at most $H 2^K$. Comparing the two bounds and returning to true probabilities gives
$ p-prob[y_i in S] <= (2v+2)tau+eta/2+ln(H 2^K)/(m eta) <= epsilon. $
Complements give the other direction. No independence between families was used.

*Bit cost.* Do not enumerate the subsets. For family $i$ their intermediate weights sum to $Z'_i=product_a(1+u_(i a))$. The sum over subsets containing pattern $a$ is $Z'_i u_(i a)/(1+u_(i a))$. Dotting these quantities with the estimated pattern law gives exactly the family contribution to the score. Each stored weight is $(1+eta)^h/(1+eta mu_i(a))^j$ after $j$ rounds with $h$ hits. Its numerator and denominator have bit lengths at most linear in $m$ times the input precision and root-law encoding lengths. Recompute totals and scores from these weights, so clearing the temporary denominators costs polynomial time in their combined lengths, without carrying them into the next round. There are polynomially many calls in $H,m,L_(max)$, each with precision $tau$; the dense pattern table costs at most $K<=B_(max)$ entries per family. This proves the stated bit bound. #h(1fr) $square$

*Necessity at constant error.* For $epsilon<1/2$, a uniform law on $K$ patterns needs at least $(1-epsilon)K$ samples by the missing mass. Separately, use all nonzero parities on $v$ fair bits, one binary answer per family. They are polynomial comparisons by expanding the parity product. Any list of at most $v$ points lies in an affine hyperplane and misses one value of some parity. Thus both terms in the length bound are needed in general at fixed error.

*Gaussian families.* For the setting of Theorem 2 take the same grid for all families, using the largest comparison count and degree (each increased to one if zero) in the grid precision. The replacement bound holds for every event of each family separately, at cost at most $epsilon/32$ in error. Apply Theorem 5 on the grid at tolerance $epsilon/2$. This gives one list of rational points with all the required marginal laws, of length $O((K+log_2 H)/epsilon^2)$ in polynomial time for fixed maximum count and degree. It is not a total variation approximation on the underlying real coordinates.

*Finding an answering tape.* On the same product space let $A$ be any set of words, for instance tapes on which a given trial answers rather than returning a blank. Suppose some real score
$ F=c+sum_j w_j f_j, quad F<=0 " off " A, quad avg F>epsilon sum_j abs(w_j) $
exists, where each $f_j$ is the indicator of an arbitrary event of some one family. The list necessarily meets $A$: its empirical score is positive. Neither the score nor its events, weights or chosen families need be supplied. It suffices to construct the common list and test membership in $A$. An approximation to the indicator in mean alone would not justify this step, since the exceptional set could contain the entire list.

For example, on polynomially many fair bits enumerate all families printed by a fixed polynomial-time printer from an $n$-bit input and at most $C n$ extra bits per family, for a fixed $C$. Apply explicit length, scope and width caps and skip malformed outputs. For $epsilon=2^(-p)$ with $2^d(log_2 n+log_2 B_(max)+log_2(1\/epsilon))=O(n)$ this takes $2^(O(n))$ time, including polynomial-time verification of the printed tapes. In fact, include every $n$-bit input in the family index: this adds only $n$ to the logarithmic term and still takes $2^(O(n))$ time. One list then works simultaneously at all inputs, without printing any of their witnessing scores. If every input has such a score, some list entry answers at least a $1/m$ fraction of inputs by double counting. This is a sufficient condition on the answering set, not a statement that every trial admits such a score.

= Local tables and long parities

A local summand can meet many others at one bit. We now allow a second kind of summand that can read arbitrarily many bits. For these we bound how many different parities read any one bit, with an exception for certain dyadic coefficients. Write $chi_a (x)=(-1)^⟨a,x⟩$ for a binary mask $a$, identified with its support.

*Mean hypothesis.* For each fixed integer $R>=1$ suppose we have the following deterministic algorithm. On independent bits $X$ with explicit rational one-probabilities in $[0,1]$, give it a list of masks $a_j$ and binary-encoded rational turns $u_j$ in units of $pi$. Each coordinate occurs in at most $R$ masks, counting occurrences in the supplied coordinates. For rational $0<xi<=1/2$ it returns a complex rational $z$ with
$ abs(z-avg product_j exp(upright(i) pi u_j chi_(a_j) (X)))<=xi $
in $(N+1\/xi)^(O_R (1))$ bit operations, where $N>=2$ charges the number of bits of $X$ and all explicit data including $xi$. There is no bound on mask length or on the sum of squared turns. Empty masks contribute scalar phases.

The companion argument _BiasedRead_, §§1–6, gives this pure rotation estimate. Its §7 treats a fixed Boolean combination of a fixed number of thresholds of parities at fixed read per comparison. We use only the mean algorithm as an external input. In particular we do not assume it returns any words.

*Theorem 6 (mixed comparisons).* Assume the mean hypothesis. On the above product of $v$ bit laws take $k>=1$ comparisons of sums of rational tables of scope at most $d$ and rational multiples of parity signs. Orient each comparison as a weak or strict lower bound, subtract its threshold and clear denominators by a positive multiple. For a strict test subtract one _after_ clearing. Combine identical masks, using one coefficient vector across the comparisons and absorbing the empty mask into the constants. The answers are then $S_i>=0$ for integer scores
$ S_i (x)=sum_j T_(i j) (x)+sum_a c_(i a) chi_a (x). $
Use $U_i,b_i,B$ as in Theorem 1, for instance with $U_i$ the sum of the maximum absolute table entries and the absolute parity coefficients in score $i$. For a nonnegative integer $q$ exempt a mask from the read bound if
$ (2 c_(i a))/2^(b_i) in 2^(-q) bb(Z) quad "for every" i. $
Suppose each bit occurs in at most $R$ distinct nonexempt masks in the whole family. Neither the tables nor the exempt masks have an incidence bound.

For rational $0<epsilon<=1$ one can deterministically construct a nonempty uniform list of supported words, repetitions allowed, whose joint answer law has total variation error at most $epsilon$. With $D=max(d,q)$ the bit cost is
$ (L+B+1\/epsilon)^(O_R (2^D)), $
where $L$ charges $v$ and all explicit inputs including masks, laws and precision. The list works for every subsequent Boolean event on the answers. For fixed $R,d,q$ this gives the growing comparison counts of Theorem 1 at the same score widths. A bound on read separately in each comparison would in general give a bound growing with $k$.

*Proof.* The half-interval and packing arguments of Lemma 5 use only the integer scores and their bounds. They give $H$ tests, polynomially many in $L+B+1\/epsilon$, with uniform event error $epsilon/8$ and sum of coefficient moduli at most $P=product_i (2b_i-1)$. At a sampled tuple of integer frequencies $r_i$ the test is
$ product_(i,j) e(r_i T_(i j) (x)\/2^(b_i)) dot product_a exp(upright(i) pi u_a chi_a (x)), quad u_a=2 sum_i (r_i c_(i a))/2^(b_i). $
Thus there is just one rotation per mask, and every exempt turn belongs to $2^(-q) bb(Z)$. Keep the turns exact rather than replacing the phases by rational contractions.

*The Gram queries.* Use the prefix selection of Theorem 3 with the full suffix functions as components of the vectors. Here every factor has modulus one, so a table wholly on the unread bits cancels against its conjugate in the inner product. For a touched table take the difference of its two restricted turns on the same remaining arguments. This loses at least one argument and never takes a union of scopes. For two prefixes $p,p'$ on sites $J$ the rotation on $a$ becomes one rotation on $a ∖ J$ with turn
$ u_a (chi_(a ∩ J) (p)-chi_(a ∩ J) (p')) in {0,2u_a,-2u_a}. $
Hence read among the nonexempt occurrences never increases, even if suffix masks coincide and we do not merge them. A positive grid depth drops by one, since doubling takes $2^(-q) bb(Z)$ into $2^(1-q) bb(Z)$. At depth zero an integer turn gives the same phase on both signs. After $D$ such steps every table and exempt rotation is scalar. Include their combined phase as an empty mask in the mean request.

*From means to words.* For $v=0$ use the empty word. Otherwise perform the outer selection even if $D=0$: a mean alone would not give a list. Take $rho=epsilon/(4P)$ and use
$ m=ceil((4H v^2)/rho^2), quad gamma=rho^2/(16H v^2). $
For each pair and component estimate its Gram product mean under the original independent suffix law to modulus error $gamma$. When only scalars and bounded-read rotations remain use the mean hypothesis at $gamma/2$ and round its answer to dyadics within $gamma/2$ in modulus. Otherwise recursively construct a list for this single product at tolerance $gamma/2$ and evaluate its empirical mean to $gamma/2$. For this evaluation sum turns exactly in common units modulo a full circle on each word and use the phase computation in the proof of Theorem 1. An empty suffix needs only this evaluation. Average real parts and reflect one triangle as before.

By @selection and the continuation argument of Theorem 3 this yields simultaneous error at most $rho$ on the exact tests. The outer selection extends only supported prefixes, and returns its own $m$ words, not any data from inside the mean algorithm. For every answer event the two applications of the same pointwise approximation and the comparison of test means cost at most
$ 2(epsilon/8)+P rho=epsilon/2. $
Evaluate the original comparisons exactly on the list. No Fourier coefficients are needed.

*Bit cost.* Put $A=L+B+1\/epsilon$. The denominators of the turns divide a common power of two of bit length $O(1+max_i b_i)$, using full circles for tables and units of $pi$ for rotations. Reduction modulo the corresponding period keeps this bound through every difference. Restriction does not enlarge any table or mask. At depth $j$ the log reciprocal tolerance is $O(2^j log A)$ by the recurrence of Theorem 3 with an extra factor two in inverse accuracy. The tolerance itself has bit length at most $2^j$ times a polynomial in $A$. Use fresh rational scores from multiplicities and matrix entries as in that theorem; the phase evaluations can be rounded to a common dyadic precision within their error allowance. Thus the number of child requests and the local selection work apart from answering them are each $A^(O(2^j))$ per node. There are at most $max(1,D)$ levels of selection. Multiplying the branching bounds and allowing the polynomial bit cost of the terminal algorithm, including reading its outputs, gives $A^(O_R (2^D))$. $square$

*Parity recovery.* Under the same mean hypothesis, Theorem 4 holds for the sign of one mixed comparison with bit cost $(L+1\/tau)^(O_R (2^D))$. Indeed in the prefix mass calculation the two copies have total nonexempt read at most $2R$, even on the shared suffix. Keep the original cleared coefficients and widths in both copies, so exempt masks stay exempt. The two additional weight comparisons use only unary tables. All four widths are polynomial in $L$, and replacing $d$ by $max(1,d)$ costs at most an absolute factor in the exponent. The rank argument and the optimality proof are unchanged. The decoder again pins nonpivot bits to zero, which only restricts tables and shortens masks.

*Separate families.* Theorem 5 likewise applies to $H$ mixed families with common bounds $R,d,q$, under the same hypothesis. Make the pinned bits deterministic without changing any score, width or exemption. Theorem 6 then supplies every required conditional law estimate, and the recorded answers on a word are exact. With $K,B_(max),L_(max)$ as in Theorem 5 the common supported list has length and bit cost respectively
$ ceil(8(K+ceil(log_2 H))/epsilon^2), quad H^(O(1)) (L_(max)+B_(max)+1\/epsilon)^(O_R (2^D)). $
Both read and the width product are bounded within each family separately; only the separate answer laws are guaranteed.

= Threshold circuits with a supplied low-rank part

Consider a layer of threshold gates on independent bits followed by one or more threshold tests. A large rank of the entire weight matrix need not cause difficulty if the rows left after subtracting a low-rank matrix are local. This application uses Theorems 1 and 5, not the mean hypothesis of Theorem 6.

*Theorem 7.* Let the $v$ bits have explicit rational product law. Let $s,k>=1$. For $1<=i<=s$ and $1<=l<=k$ write
$ h_i (x)=bold(1){(L_i+E_i)x>=theta_i}, quad Y_l (x)=bold(1){sum_i beta_(l i) h_i (x)>=tau_l}. $
All numbers are rationals encoded in binary, including the supplied matrices $L,E$ and $0<epsilon<=1$. Suppose $L$ has rank $r$ and each row of $E$ has at most $d$ nonzero entries. Charge to $N>=2$ all data, dimensions and precision. Let $b_i$ be the cleared score width from Theorem 1 for the original bottom comparison, and $c_l$ the analogous width for the top comparison on arbitrary Boolean answers. For the collection $cal(I)$ of independent row subsets of $L$, including the empty set, put
$ A=sum_(I in cal(I)) 2^(abs(I)), quad B_(star) = (product_l c_l) max_(I in cal(I)) product_(i in I) b_i. $
A deterministic algorithm constructs a nonempty uniform list of supported words with total variation error at most $epsilon$ on the joint answer $Y$. Its bit cost is
$ (N+B_(star)+A\/epsilon)^(O(2^d)) <= (N^(r+k)+1\/epsilon)^(O(2^d)). $
In particular it estimates every subsequent event on those answers. No margin, separator, bound on column incidence or rank bound on $L+E$ is needed. At fixed $d,k$ and polynomial input size, the time is subexponential in $v$ for $r=o(v\/log v)$ and $log(1\/epsilon)=o(v)$. For $H$ separate families, Theorem 5's same list length suffices, taking the maxima of the cost parameters and paying an additional $H^(O(1))$ factor. The decomposition is input, not inferred by rounding real gates.

*An identity for affine signs.* Fix $x$ temporarily. Write $rho_i=theta_i-E_i x-t^i$ with $t$ sufficiently small and positive, and set $a_i (y)=bold(1){L_i y>rho_i}$. Thus $a_i (x)=h_i (x)$, including equality. One may instead add $t^i$ for a strict test. Work off the perturbed hyperplanes. Choose a centre $u$, initially zero. For independent $I$ define
$ G_I=L_I L_I^⊤, quad lambda_I=G_I^(-1) (rho_I-L_I u), quad z_I=u+L_I^⊤ lambda_I, quad sigma_(I i)=bold(1){lambda_(I i)>0}. $
Here $L_I$ denotes the submatrix with those rows and $z_∅=u$. Take $u$ independent of $t$; the empty guard is always true. Every multiplier is nonzero because its own perturbation has nonzero coefficient by positive definiteness of the inverse. Every unselected hyperplane misses $z_I$ because its own perturbation has distinct exponent. The $2^(abs(I))$ assignments on $I$ are realizable near $z_I$ with all other signs unchanged: the selected linear map is onto.

Put $g_I (y)=bold(1){a_I (y)=sigma_I}$. For any function $f$ of the signs let $Delta_I f$ be the sum of $f$ on those nearby patterns, weighted by $(-1)$ to the number of differences from $sigma_I$ on $I$. Then
$ f(a(y))=sum_(I in cal(I)) g_I (y) Delta_I f. $ <guard-dual>
Indeed, expand in squarefree monomials. For any dependent support take a nonzero relation $sum_i alpha_i L_i=0$, negated if necessary so $-sum_i alpha_i rho_i<=0$. The sign pattern making every nonzero $alpha_i (L_i y-rho_i)$ positive is impossible. Expand its zero indicator, multiplying by any leftover factors of the monomial. This reduces the degree. Thus independent monomials span; replacing them by $g_I$ is triangular with diagonal $±1$.

Now $Delta_I g_J$ vanishes by cancellation unless $I ⊆ J$, and equals one for $I=J$. For proper inclusion,
$ sum_(j in J ∖ I) lambda_(J j) (L_j z_I-rho_j) = (z_J-u)^⊤ (z_I-z_J) = -norm(z_I-z_J)^2 < 0. $
The selected equalities cancel the terms in $I$. Also $z_I-u$ lies in the row span of $L_I$, perpendicular to $z_I-z_J$, and an extra hyperplane misses $z_I$. Thus a required extra sign fails on all nearby patterns. This proves @guard-dual. Projection-based polarization also occurs in #link("https://arxiv.org/abs/math/0512475")[Agapito and Godinho's polytope decompositions]; the identity here concerns an entire arrangement, with input-dependent offsets.

*Estimating the joint law.* Use @guard-dual at $y=x$ for every output-event indicator at once. For each $I$ condition on the bits in the union of its residual supports, at most $d abs(I)$ bits. Enumerate supported assignments with their exact probabilities. The selected projection and signs are now fixed. Every other answer at $z_I$ is a table on the at most $d$ bits of its own residual. For each selected pattern the top scores are sums of such tables and constants. The guard consists of at most $r$ original bottom comparisons or complements. Estimate the joint law of these comparisons and the $k$ top scores by Theorem 1, at tolerance $delta=xi/A$ for requested event error $0<xi<1$. Retain the guard-success mass for each top pattern, without dividing by its probability. Sum with the indicated signs and assignment probabilities. For every event the absolute error is at most $sum_I 2^(abs(I)) delta=xi$, since the assignment probabilities sum to one separately for each $I$.

The resulting vector may be signed. Replace negative entries by zero, then normalize. Relative to the true law, total positive excess and total deficit are each at most $xi$ before clipping, and neither increases on clipping. The mass left is positive. If normalization decreases entries it cannot increase positive excess; otherwise it cannot increase deficit. These two quantities agree after normalization, proving the same total variation estimate. This procedure works under any supported prefix by making the pinned coordinates deterministic. The proof of Theorem 5 needs only these conditional estimates and exact evaluation on words. It now gives the asserted uniform list, not a signed sample.

*Bit bounds.* Extend only independent index sets in increasing order, trying at most $s$ extensions per set. Compute projections by rational elimination. Minors bound all coefficient lengths by a polynomial in $N$; decide perturbation signs by the first nonzero coefficient, with no numerical infinitesimals. A single perturbation works simultaneously for sufficiently small $t$ by finiteness. Use the original cleared widths for guards and clear each top score once before substitution. The width product per call is at most $B_(star)$. If $2^d>N$, enumerate the at most $2^v$ words to compute the conditional laws exactly instead: $v<=N<2^d$ and the probabilities have a common denominator of polynomial bit length. Otherwise each local table has at most $N$ entries. There are at most $2^(d r) A$ calls per estimate, absorbed since $A>=2^r$. The local scope is at most $max(1,d)$. Even adding rational outputs by multiplying denominators costs polynomial time in their total length. The inverse tolerances needed in Theorem 5 are polynomial in $N$ and $1\/epsilon$, and $2^k<=B_(star)$. This proves the clock, since $A<=sum_(j=0)^r 2^j binom(s,j)$ and all widths are polynomial in $N$.

*Sparse differences suffice.* The same bound holds if for each independent $I$ we are given, or can compute within the bound, a set of at most $d abs(I)$ coordinates whose removal leaves each difference $E_j-alpha E_I$ supported on at most $d$ coordinates whenever $j ∉ I$ and $L_j=alpha L_I$. The individual residual rows may now be dense. To see this take $u=(T,T^2,dots,T^v)$ for sufficiently large $T$, before the small perturbation. Every row of $G_I^(-1) L_I$ is nonzero, so the leading power determines the corresponding multiplier sign independently of $x$. A row outside the selected span has nonzero orthogonal remainder and hence a fixed answer at $z_I$ by the same argument. For a dependent row the comparison reduces to the sign of
$ alpha theta_I-theta_j+(E_j-alpha E_I)x+t^j-sum_(i in I) alpha_i t^i. $
Condition just on the indicated coordinates. The leading power of $T$, then the constant, then the smallest remaining power of $t$ decide each sign. The same bit bounds apply. Taking the union of selected residual supports recovers the original hypothesis.

For example, let all rows of $L$ be the same nonzero row and write $E_i=E_0+F_i$ with a common dense row $E_0$ and one-coordinate rows $F_i$. Every nonempty independent set has one row, and every relevant difference is supported on at most two bits. No pinning is necessary.

= Recovering the low-rank part from the weights

Suppose only the matrix $W=L+E$ of bottom weights is supplied. We now bound the number of errors in each column as well as in each row. For a vector $z$ write $norm(z)_0$ for its number of nonzero entries. Let $D_R,D_C$ be the minimum such numbers for nonzero vectors in the row and column spaces of $L$, respectively, taking the minimum over the empty set to be infinity. For rational matrices these distances are unchanged over the reals: requiring specified coordinates to vanish gives a rational linear system, and its rank does not change.

*Theorem 8 (implicit recovery).* Let $W$ be an explicit rational $s$ by $v$ matrix and $d,gamma$ nonnegative integers. Suppose $W=L+E$ over the rationals, where $L$ has rank $r$ and each row of $E$ has at most $d$ nonzeros and each column at most $gamma$. Suppose either
$ D_R>2d quad "and" quad D_C>2 gamma (r+1), $ <recover-columns>
or
$ D_C>2 gamma quad "and" quad D_R>2d(r+1). $ <recover-rows>
Then this decomposition is unique among all decompositions with rank at most $r$ and the same sparsity bounds, even without distance conditions on the alternatives. Given just $W,d,gamma$, one can recover $L,E$ deterministically in $r^(O(r)) N^(O(1))$ bit operations, with a constant rank factor at zero. Here $N>=2$ charges the full binary input and dimensions. Neither the rank, the distances, the successful orientation nor the error positions need be given.

Conversely, for every $r,d,gamma>=1$ and every pair of positive integers $D_R,D_C$ satisfying neither @recover-columns nor @recover-rows, there are dimensions and a rational $W$ with two distinct decompositions of rank exactly $r$, both with exactly those distances and within both error bounds. Thus the criterion is sharp for guarantees based only on these parameters, not for every fixed pair of dimensions.

*Uniqueness.* Assume @recover-columns; transposition handles @recover-rows. Let $W=L'+E'$ be an alternative of rank $q<=r$. Express each nonbasis column of $L'$ in a column basis. The resulting relations span its kernel, since on the nonbasis coordinates they form the identity. Each such relation $c$ satisfies
$ L c=(E'-E)c, quad norm(L c)_0<=2 gamma (q+1)<D_C. $
Thus $L c=0$. Kernel inclusion and the ranks force equal kernels, hence equal row spaces. Every row of $L-L'$ is in this common space and has weight at most $2d<D_R$, proving equality.

*Finding a fit.* We give a deterministic search used twice in the recovery. On $m$ indexed observations $a_i in bb(Q)^t$, $f_i in bb(Q)$, seek $x$ satisfying $a_i^⊤ x=f_i$ with at most $u$ disagreements. Always check candidates on all observations. The search is guaranteed to find a fit if one exists for which every linear hyperplane in $bb(R)^t$ misses at least $u+1$ of the agreeing predictors. Call those agreeing observations good. This condition also makes the fit unique: a different vector would disagree on all good predictors outside the hyperplane perpendicular to the difference. Without the condition the search may report failure. Its cost is $t^(O(t))$ times a polynomial in the input length. For $t=0$ simply test the empty vector.

For $t>=1$, greedily extract a maximal independent subset of the remaining predictors and remove its indices, for $2u+1$ rounds or until no nonzero predictor remains. Retain the extracted indices, including separate occurrences of equal observations. Their number $M$ is at most $t(2u+1)$. For any hyperplane, either every outside index was extracted, or in each round the remaining predictors spanned more than that hyperplane could contain, so an outside index was extracted. In the latter case at most $u$ of the $2u+1$ or more outside indices are bad. Thus at least $u+1$ retained good predictors lie outside every hyperplane. For $M<=1$ just try a basis from the retained pool if one exists.

*An elementary normalization.* Suppose $h$ real vectors $y_i$ in dimension $t$ have at least $q=ceil(rho h)$ members outside every linear hyperplane, where $0<rho<=1$. By a common invertible map and individual positive rescalings they can be made into vectors $z_i$ with
$ norm(z_i)<=1, quad 1/h sum_i z_i z_i^⊤=rho/(2t) I. $
Start with weights $w_i=1$ and put $S=sum_i w_i y_i y_i^⊤$, positive definite by spanning. Whenever $w_i y_i^⊤ S^(-1) y_i>2t/q$, halve $w_i$ and update $S$. The determinant is multiplied by $1-w_i y_i^⊤ S^(-1)y_i/2$ using the old weight, by the rank-one determinant formula. Thus after $a$ halvings it is at most its initial value times $exp(-a t/q)$. But fewer than $q$ indices can have received more than $a/q$ halvings. The others span, so by expanding the determinant by Cauchy–Binet it is at least $c 2^(-a t/q)$, with $c>0$ the least squared nonzero basis determinant of the original vectors. These bounds are incompatible for arbitrarily large $a$. At termination take
$ z_i=sqrt((rho h w_i)/(2t)) S^(-1/2) y_i. $
The stopping condition and $rho h<=q$ give the norm bound, and summation gives the identity. No normalization will be computed by the algorithm.

*Enumerating short walks.* For $M>=2$ take a prime $p$ between $P=16t^2 ceil(log_2(M+1))$ and $16P$. Put $ell=ceil(log_p M)$ and $h=p^ell$. Assign the retained indices to the vertices of $bb(F)_p^ell$ by cycling through the pool. Each occurs at least $h/(2M)$ times, so outside each hyperplane the good vertices have fraction at least $(u+1)/(2M)>=alpha=1/(4t)$.

For completeness trial division suffices to find the prime. The sum of binary logarithms of primes up to $P$ is at most $4P$: on each interval $(2^(j-1),2^j]$ their product divides $binom(2^j,2^(j-1))<=2^(2^j)$, and one sums up to the next power of two. For $X=16P>=512$, the central binomial coefficient in row $X$ is at least $2^X/(X+1)$. As in Lemma 4, the power of each prime dividing it is at most $X$, and only primes at most $sqrt(X)$ can occur more than once. Thus the sum up to $X$ is at least $X-log_2(X+1)-sqrt(X)log_2 X>4P$, using $log_2 X<=sqrt(X)/2$ and $log_2(X+1)<=X/8$ in this range.

From each vertex allow the $p^2$ steps
$ a(1,x,x^2,dots,x^(ell-1)), quad a,x in bb(F)_p, $
adding the indicated vector and counting loops and multiplicities. Let $T$ average over neighbors. On mean-zero functions it contracts the uniform root mean square by a factor at most
$ lambda=(ell-1)/p<=1/(16t^2). $
Indeed the characters $e(⟨b,z⟩/p)$ form an orthonormal basis by geometric summation. For $b!=0$ the eigenvalue is the fraction of $x$ at which the nonzero polynomial with coefficient vector $b$ vanishes, by averaging over $a$ first. Its degree is at most $ell-1$.

Start with all vertices in $V_0$. Put a vertex in $V_(j+1)$ if its good neighbors in $V_j$ have predictors spanning the whole space. We claim that at most an $alpha/2$ fraction is missing from each $V_j$. Indeed, assuming this for $V_j$, keep the predictors at good vertices in $V_j$ and set all others to zero. Outside every hyperplane at least a $rho=alpha/2$ fraction remain. Normalize these $h$ vectors as above and put $F(i)=z_i z_i^⊤$, of mean $b I$ with $b=alpha/(4t)$. The mean squared Frobenius norm after centering is at most $avg_i norm(z_i)^4<=avg_i norm(z_i)^2=t b$. Applying the contraction entry by entry gives
$ avg_i norm((T F)(i)-b I)_F^2<=lambda^2 t b. $
At a vertex missing from $V_(j+1)$ the neighborhood matrix is singular, since normalization preserves spans up to the common invertible map. The squared deviation there is at least $b^2$, by testing a unit kernel vector. The missing fraction is therefore at most $lambda^2 t/b<=1/(16t)<=alpha/2$, proving the induction.

Starting in $V_t$, one can now move to a good neighbor in $V_(t-1)$, then a good neighbor in $V_(t-2)$ and so on, each time outside the span of the predictors already chosen. Thus among all walks of length $t$ there is one whose $t$ vertices _after_ the start give a good basis. Enumerate all starts and walks, solve on each independent tuple and check the full residual. Neither goodness nor the sets $V_j$ need be known. There are at most $h p^(2t)$ walks, with $h<=p M$ and $p=O(t^2 log(M+1))$. Since $(ln(M+1))^j<=j! (M+1)$ for integers $j>=0$, the count is $t^(O(t))$ times a polynomial in $M$. Extraction stops after at most $m$ nonempty rounds even for large binary $u$. The graph arithmetic and each exact rational solve and check take polynomial bit time in the fitting input, by elimination and the minor bounds below.

*Recovering the spaces.* First assume @recover-columns and use rank cap $r$. Write $W^J$ for the columns indexed by $J$ and $W^j$ for one column, and likewise for $L$. Scan the columns, keeping indices $J$ of an independent set of true columns, initially empty. At size $t=abs(J)$ use the fitting search on the rows of
$ W^J x=W^j, quad u=gamma (t+1). $
Any accepted fit is a true relation, since $norm(L^J x-L^j)_0<=2u<D_C$. Conversely, a true relation agrees except possibly on the at most $u$ rows touched by errors in the indicated columns. For any nonzero real $z$ the vector $L^J z$ is nonzero and has weight at least $D_C$. Even after removing those touched rows, more than $u$ good predictors therefore lie outside the hyperplane perpendicular to $z$. This proves the search guarantee, including the direct zero-column test when $J$ is empty.

On rejection add $j$ to $J$, aborting this attempt if it would exceed the cap. Record a unit column for each newly selected index and extend previous coordinates by zeros. The final coordinate matrix $B$ contains the identity on $J$ and satisfies $L=L^J B$. Thus its row space equals that of $L$. For each row $W_i$ separately fit
$ B^⊤ x=W_i^⊤, quad u=d. $
The true row is $x^⊤ B$ for some $x$. Every nonzero combination of the rows of $B$ has weight at least $D_R>2d$, so after discarding at most $d$ errors the fitting condition again holds. Return these fitted rows as $L$ and subtract to get $E$.

Try both orientations, interchanging the budgets on transposition. Abort on a failed final fit and accept only after checking the rank cap and both sparsity bounds on the proposed decomposition in the original coordinates. Try caps from zero to $min(s,v)$ in increasing order. By uniqueness no smaller cap can succeed, and at the true cap one orientation succeeds and any verified answer is correct. This is not a test of the distance promise. Rank zero gives $(0,W)$; if either error budget is zero the only possible pair is $(W,0)$.

*Bit cost and counting.* Clear denominators of $W$ once with their product, giving integer entries of $O(N)$ bits. At cap at most $r$, first-stage solutions are ratios of minors with $O(r(N+log(r+1)))$ bits for positive $r$, by the determinant expansion. These solves use the original observed columns, not previously fitted values. Clear the polynomially many denominators of $B$ and $W$ jointly for the second stage; the same determinant estimate now gives polynomial bit lengths for its solutions, the resulting rows and the residuals. Fraction-free elimination or reduced rational elimination suffices throughout, also in an unsuccessful orientation. The two stages are successive, not nested searches over candidates. There are only polynomially many fitting calls through the true cap. This proves the recovery clock.

In Theorem 7 one may therefore supply $W,d,gamma$ in place of $L,E$ under either distance promise. With $N$ now charging the whole circuit input, law and precision, the joint list has the same guarantee at bit cost
$ r^(O(r)) N^(O(1)) + (N+B_(star)+A\/epsilon)^(O(2^d)). $
Indeed the recovered input length is polynomial in $N$, the bottom widths use the original comparisons with weights $W$, and $A,B_(star)$ use independence in the recovered $L$. The coarser bound $(N^(r+k)+1\/epsilon)^(O(2^d))$ still holds since $r<=N$. Only recovery has the stated rank dependence with an absolute polynomial exponent on $N$.

*Exact distances outside the two regimes.* Assume $r,d,gamma>=1$. If $D_R<=2d$, use $r$ disjoint diagonal all-ones blocks of height $D_C$ and width $D_R$, zero elsewhere. In a second matrix double one row in the first block. Both have rank $r$ and the prescribed distances, since each space has a basis with disjoint full block supports. On the changed row use entries of the first matrix on one part of the block and of the second on the other, splitting the width into two parts of size at most $d$ each. This gives a common observation with at most one error per column. Transpose for $D_C<=2 gamma$.

All remaining pairs outside the regimes satisfy $D_R<=2d(r+1)$ and $D_C<=2 gamma (r+1)$. Let $V$ be the $2r$ by $r$ Vandermonde matrix of powers zero through $r-1$ at distinct rational points and put $P=V(V^⊤ V)^(-1)V^⊤$. The symmetric matrices $P$ and $P-I$ have rank $r$ and spaces respectively the image of $V$ and its orthogonal complement. Both spaces have distance $r+1$, with a word supported on _any_ specified $r+1$ positions. For the image use the root bound and the polynomial vanishing just on the other $r-1$ points. For the complement use independence of any $r$ rows of $V$ and a dependence on the prescribed $r+1$ rows, necessarily using each one.

With $U$ the $2 gamma$ by $2d$ all-ones matrix take
$ L_1=P ⊗ U, quad L_2=(P-I) ⊗ U. $
Each row-space coordinate is repeated $2d$ times and each column-space coordinate $2 gamma$ times. Their difference is $I ⊗ U$. Split its diagonal blocks into complementary checkerboards $C_1,C_2$, zero off the blocks. Each has $d$ ones per row and $gamma$ per column. Thus $W=L_1-C_1=L_2+C_2$ works at both upper endpoints simultaneously.

To reach the specified pair, choose the same $r+1$ block indices for both axes and reserve one diagonal entry there. Delete $2d(r+1)-D_R$ columns and $2 gamma (r+1)-D_C$ rows within those blocks, avoiding the reserved column and row. Apply the deletions to both decompositions and the observation. On either space deleting fewer coordinates than its distance is injective and lowers the distance by at most the number deleted. Here it lowers it by exactly that number, by the full-support words on the chosen blocks. More explicitly, deleting columns preserves rank by injectivity on the row space, hence leaves the column space unchanged; deleting rows then preserves rank by injectivity on the column space and leaves the shortened row space unchanged. The reserved entry still differs and neither error count can increase. This proves the converse. $square$

*Dimensions at simultaneous equality.* In fact the unpunctured example uses the fewest possible rows and columns at those endpoints. Let $Delta=L-L'$ for an ambiguity with rank of $L'$ at most $r$, and let $U,U'$ be the two column spaces. If the image of $U'$ modulo $U$ has dimension less than $r$, take the column relations of $L'$ modulo $U$ relative to a basis as in the uniqueness proof. Each uses at most $r$ columns, so $Delta c$ lies in $U$ and has weight at most $2 gamma r<D_C$. Thus $Delta$ kills the entire kernel modulo $U$, in particular the kernel of $L'$, giving uniqueness as before. Hence both column spaces have dimension $r$ with zero intersection, and likewise both row spaces by transposition. The stacked matrix has rank $2r$, so the pairs $(L x,L' x)$ fill $U × U'$ and the image of $Delta$ is $U+U'$. Any $r+1$ columns of a column basis of $Delta$ span a space meeting $U$ nontrivially. Their combined support therefore has size at least $2 gamma (r+1)$, forcing all $r+1$ supports to be disjoint and of size $2 gamma$ each. Every pair of basis columns occurs in such a subset. Thus $s>=4 gamma r$ and, by transposition, $v>=4d r$.

= Lean formalization

Theorems 4 and 5 are paper applications. The formalization below concerns the counting machinery, not parity recovery or the simultaneous construction across families.

For Theorem 6, `ParityScope.lean` proves the phase reduction, not the counting algorithm. `packed_value` identifies the exact packed tests; `Rotation.child_turn`, `Test.child_value` and `Test.descent` check conjugate restriction, the turn alternatives, nonincreasing read and decreasing table scope. `panel_grid` and `packed_grid_terminal` show that after at least $max(d,q)$ steps the exempt masks contribute only scalar phases and the remaining product obeys the nonexempt read bound. The Lean period for $b$ extra bits is $2^(b+2)$. Input normalization, mixed empirical selection, event transfer, the mean algorithm and bit costs are not formalized here.

Theorem 7 is partially formalized. `ProjectionGuard.lean` proves projection existence, patch realizability and guard duality. `GuardPerturb.lean` preserves weak and strict answers with one perturbation across the finite input law. `GuardSpan.lean` proves signed interpolation by eliminating dependent patterns. `GuardJoint.lean` reduces the estimate to conditional laws. In `GuardSparse.lean`, `sparseJoint` pins the selected support union, identifies the remaining local tables and converts estimates on the pinned product laws into a probability law within $A delta$ on every event when $A delta<1$. `sparseCall_card_le` bounds the calls by $2^(d r) A$. For the rational weak comparisons above, `GuardPanel.rational_estimate` computes the conditional estimates by integer score panels and gives a probability vector within $3 xi\/4$ on every event. `estimate_cost` bounds compressor invocations, not bit operations. `GuardList.rational_list` constructs one supported uniform list of length $ceil(2 dot 2^k\/epsilon)$, with the same error bound $epsilon$ on every output event. The proof uses a common perturbation for all prefix laws and rounds with the identity kernel. Effective sign computation, the sparse-difference extension and the full bit clock remain outside this proof.

For Theorem 8, `ImplicitRecovery.ker_eq_span_short` proves generation by short relations and `global_uniqueness` proves uniqueness against any alternative of at most the given rank, in either orientation. The deterministic search, its bit clock and the sharpness constructions are not yet formalized.

For sums of local integer tables, `integer_counting` in `FiniteCounting.lean` proves that one nonempty list of supported inputs approximates every event in the joint answer bits within $3 epsilon/4$. It allows zero-mass letters and accepts equality at the threshold. The result includes bounds on the number of sampled tests and on recursive calls. The signed digit expansions, coefficient estimates, sampler bias and rounding estimates are proved, not assumed. `progressionList_valid` proves the error bound for the rational sampler at every real frequency.

`rational_counting` and `monomial_counting` give the supported list and rational estimates for the original comparisons. Lean checks denominator clearing and the reduced supports on both cubes. The proof uses `rational_panel`, with an explicit order for the mixed-radix digits. Its local evaluator reduces a rational turn modulo one and uses the Machin and Taylor sums above. It needs no exact real phase oracle.

`rational_selection` proves the error bound for the occurrences returned by the rational minimization rule, with list order breaking ties. `ProductPanel.child_valid` and `ProductPanel.child_value` check the executable restriction and conjugation of local factors. `ProductPanel.child_length` bounds the number of factors in one child by twice the parent count. `ProductPanel.realMean_cast` identifies its rational empirical real part.

For rational inputs, `ProductPanel.supported_compression` checks the output of the recursive algorithm itself. The input specifies coordinate, alphabet and test orders. The program caches the matrix, repairs letters of zero probability and uses a singleton panel at each recursive call. `ProductPanel.count_eq` gives the stated list length. `ProductPanel.compress_cost` proves that the invocation counter satisfies the full-matrix recurrence; `ProductPanel.compress_cost_bound` bounds this counter.

`ProductPanel.support_iff` identifies the exact nonzero support of the rational sampling list, including repeated indices. `ProductPanel.execute_spec` applies the event expansion to the returned list. `ProductPanel.tables_spec` checks the original rational comparisons, including equality, with no supplied bounds on the cleared scores. The same run gives a supported list, the stated length and recursion bound, and error at most $3 epsilon / 4$ simultaneously for every event.

For Theorem 2, `Independent.polynomial_product` proves the multivariate replacement estimate with arbitrary earlier coordinates already replaced. `Grid.expectation_event` identifies the atomic product integral with the finite event probability. `Grid.estimate_spec` applies the executable finite solver at accuracy $epsilon/2$ to an input grid satisfying the two tail bounds above. Using its proved error $3 epsilon/8$ gives total error at most $13 epsilon/32$. These proofs include constant slices, repeated variables and ties.

`Normal.estimate_spec` constructs the rational weights, proves the two cumulative bounds (including atoms), and obtains the same guarantee against the product of standard Gaussian laws without assuming a grid. `Normal.grid_bits` bounds the binary lengths of the points and weights. `ProductPanel.Descends.mean_payload` bounds an empirical mean at depth $j$ by $2(2^j R + floor(log m)+2)$ bits for root table payload $R$ and list length $m$. Full bit-operation bounds, as opposed to operand widths and the recursive call count, remain to be formalized.
