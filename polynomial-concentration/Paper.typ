#set document(title: "Small balls and relative movement of Hilbert polynomials on fair signs", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Small balls and relative movement of Hilbert polynomials on fair signs]

Daniel Berlin \ 26 December 2026]

*Abstract.* Let $P$ be a Hilbert-valued polynomial of degree at most $d$ in independent fair signs, with centered root mean square one and maximum influence $beta^2$. Every closed ball of radius $h$ has probability at most $C_d (beta+h^(1/d))$. Under a change of density proportional to the squared norm of a polynomial of degree at most $k$, the two terms acquire factors $(k+1)^(d/2)$ and $(k+1)^(1-1/(2d))$, respectively. Both powers are necessary, already for scalar polynomials. We also give sharp powers when the scale is measured from the target instead of the mean, or by any upper tail of the Walsh expansion. The proof uses Grebennikov’s fractional Fourier estimate for rational functions. On restrictions where a chosen coefficient nearly cancels, we keep the original small-ball event and change the weight. Independently of the small-ball estimate, we bound the probability that a scalar threshold has at least $m$ sensitive coordinates by $A_d sqrt((k+1)/m)$. More generally, reversing a random set of signs independent of the input, with each site included with probability at most $p$, changes a Hilbert polynomial by at least a positive fraction $epsilon$ of its larger endpoint norm with probability at most $A_d sqrt((k+1)p)/epsilon$ for $0<epsilon<=1$. Here $A_d=C d^2$. Neither result requires normalization. The proof transports a capped generating function of the conditional Walsh spectrum between independent live sets. It also bounds nonconstancy anywhere on a random cube under joint inclusion bounds.#footnote[Expected sources: #link("https://github.com/dberlin/random-agent-research/tree/main/polynomial-concentration")[github.com/dberlin/random-agent-research/polynomial-concentration].]

#let numbered(eq) = math.equation(block: true, numbering: "(1)", supplement: none, eq.body)
#let E = sym.EE
#let prob = math.op("Pr")
#let Var = math.op("Var")
#let Inf = math.op("Inf")

= Scales and bounds

Let $X$ be uniform on ${-1,1}^n$, $n>=1$. For a target $theta$ in a real Hilbert space write
$ F=P-theta=sum_(s=0)^d F_s, quad F_s=sum_(abs(S)=s) a_S X^S, quad L_s=norm(F_s)_2, quad X^S=product_(i in S) X_i. $
Here $d>=1$, and we always reduce by $X_i^2=1$. Only the finite spans of the coefficients matter. Let $W$ be a nonzero polynomial on the same signs with values in a possibly different Hilbert space and degree at most $k>=0$. For $h>=0$ set
$ A={norm(F)<=h}, quad mu_W (A)=frac(E[norm(W)^2 bb(1)_A],norm(W)_2^2), quad u=k+1. $
There is no independence assumption on $P$ and $W$. Define
$ R_j^2=sum_(s=j)^d L_s^2, quad b_j^2=max_i sum_(S: i in S, abs(S)>=j) norm(a_S)^2, quad 0<=j<=d. $
Thus $R_1=norm(P-E P)_2$ is the centered RMS, $R_0=norm(P-theta)_2$ the translated RMS, and $b_0=b_1=beta$ with $beta^2=max_i Inf_i (P)$ in the conditional-variance convention.

*Theorem (upper layers).* For every $j$ with $R_j>0$,
#numbered($ mu_W (A) <= C_d [u^((d-j+1)/2) b_j/R_j + u^(1-j/(2d)) (h/R_j)^(1/d)]. $) <upper>
Here and below $C_d$ may change and is at most $(C d)^(C d)$ for an absolute $C$. No control on the layers below $j$ is needed. For fixed $d,j$ neither exponent of $u$ can be decreased in this bound.

In particular the two normalizations give, separately,
$ R_1=1 & ==> mu_W (A) <= C_d [u^(d/2) beta + u^(1-1/(2d)) h^(1/d)], \
  R_0=1 & ==> mu_W (A) <= C_d [u^((d+1)/2) beta + u h^(1/d)]. $
Only the first scale is independent of the target. Taking $W=1$ removes both degree factors. When a scale is zero we do not divide by it; in particular a constant $P$ gives exactly $bb(1)_(norm(P-theta)<=h)$.

*Comparison.* For scalar polynomials, #link("https://arxiv.org/html/1507.00829v4#S3.Thmtheorem1")[Meka, O. Nguyen and Vu, arXiv v4, Proposition 3.1] give a radius term of order $(h/R_1)^(1/d)$ and an error $O_d (tau^(1/(4d+1)))$ for $tau=beta^2/(sum_i Inf_i (P))$. Since the denominator lies between $R_1^2$ and $d R_1^2$, this error has power $2/(4d+1)$ in $beta/R_1$. Their argument uses Gaussian anti-concentration and the distributional comparison of #link("https://arxiv.org/html/math/0503503v2#S3.Thmtheorem19")[Mossel, O’Donnell and Oleszkiewicz, Theorem 3.19, (21), hypothesis H4]. Our estimate is an upper bound for balls, not a comparison of distribution functions.

#link("https://arxiv.org/html/2610.08708v2#S1.Thmlemma2")[Grebennikov, Theorem 1.2] bounds the probability of a scalar disk of radius $h>0$ using disjoint top-degree coefficients of modulus at least $h$. This is a different parameter: on the unit-normalized sum of all degree-$d$ monomials, $beta^2=d/n$ but no coefficient qualifies at $h=2/sqrt(binom(n,d))$. Conversely a large matching need not make the maximum influence small relative to the variance. We use the fractional Fourier lemma from that paper and its rational detector, not the matching bound.

= A bound retaining each layer

For $s>=1$ with $L_s>0$, give each $s$-set $S$ mass $w_S=norm(a_S)^2$. Let $r_s$ be the least number of coordinates meeting sets of total mass at least $L_s^2/4$, counting each set just once. Put
$ delta_s=r_s^(-1/2)+(h/L_s)^(1/s), quad delta_0=bb(1)_(2h>=L_0). $
Omit all zero layers from sums over layers. Set $D=k+d$, $B=128 sqrt(d D)$, and for present layers $s<=l$ put
$ p_(s l)=min(1,B^(2(l-s)) L_l^2/L_s^2). $
Let $M_s$ be the supremum of $mu_V (A)$ over nonzero Hilbert polynomial weights of degree at most $k+s$, so $M_s<=1$. We prove
#numbered($ M_s <= 10^5 d^3 45^d sqrt(D) sum_(l>=s) p_(s l) min(1,delta_l) quad (L_s>0). $) <layers>
In particular, with $k$ fixed, multiplying by $L_s^2$ and summing gives
$ R_j^2 mu_W (A) <= C_(d,k) sum_(l>=j) L_l^2 delta_l, $
where the contribution $L_0^2 delta_0$ is at most $4h^2$. This form also holds for $R_j=0$. If $v_(i,l)=sum_(S: i in S, abs(S)=l) w_S$, a minimizing set of coordinates and Cauchy–Schwarz give
$ L_l^2/sqrt(r_l) <= 4 (sum_i v_(i,l)^2)^(1/2), quad 1/sqrt(r_l) <= 2 b_j/L_l quad (l>=max(1,j)). $

To see the sharp powers in the theorem, take a largest layer $L_s$ among $s>=j$, so $L_s>=R_j/sqrt(d+1)$. We may assume $h<L_s/2$ since otherwise the theorem is trivial after enlarging $C_d$. For $0<=alpha<=2$,
$ p_(s l) (L_s/L_l)^alpha <= B^((l-s)alpha). $
Indeed $min(1,y^2)<=y^alpha$ for $y>0$. For $l>=s$ with $l>0$, we have $min(1,delta_l)<=2 b_j/L_l+(h/L_l)^(1/d)$, whether or not $h<=L_l$. Apply the last display with $alpha=1$ and $alpha=1/d$. The two costs after multiplication by $p_(s l)$ are bounded by
$ 2 B^(l-s) b_j/L_s quad "and" quad B^((l-s)/d) (h/L_s)^(1/d). $
The possible direct term at zero vanishes. Since $D<=d u$ and $l-s<=d-j$, the factor $sqrt(D)$ in @layers gives the exponents $1/2+(d-j)/2$ and $1/2+(d-j)/(2d)$ in @upper. The remaining factors are at most $(C d)^(C d)$.

= Noise and products

Take $h>0$ for now. Put $f=h^2/(h^2+norm(F)^2)$. On any block of signs with the others fixed, $f-1/2$ is a rational function with numerator and denominator of degree at most $2d$, positive denominator and sup norm at most $1/2$. By #link("https://arxiv.org/html/2610.08708v2#S2.Thmlemma1")[A. Grebennikov, _Optimal bound for the polynomial Littlewood–Offord problem_, Lemma 2.1], the Walsh coefficients on that block satisfy
$ sum_S sqrt(abs(S)) hat(f)(S)^2 <= sqrt(3) d. $
Indeed the lemma bounds the sum with multiplier $lambda_m=E (X_1+dots+X_m)_+$ at $m=abs(S)$ by $2d/4$. Symmetry and interpolation of the first, second and fourth moments give $lambda_m>=sqrt(m)/(2 sqrt(3))$, since the fourth moment of the sum is at most $3m^2$.

Let $U$ be a random subset of this block, independent of the signs, with each inclusion probability at most $p$. Write $Var_U$ for variance over the signs in $U$ with everything else fixed. If $Z>=0$ depends only on signs outside the block, then
#numbered($ E[Z Var_U f] <= sqrt(3) d sqrt(p) E Z. $) <noise>
Here the expectation includes the choice of $U$. Conditional on the outside signs, Parseval gives the sum of $hat(f)(S)^2$ times $Pr(S inter U != emptyset)$, which is at most $min(1,p abs(S))<=sqrt(p abs(S))$. There is no need for independent inclusions.

We use sign hypercontractivity $norm(V)_p<=(p-1)^(m/2) norm(V)_2$ for $p>=2$ and degree at most $m$; see #link("https://arxiv.org/html/math/0503503v2#S3.SS2")[Mossel, O’Donnell and Oleszkiewicz, §3.2]. The scalar bound lifts by Minkowski in $L^(p/2)$ applied to the sum of squared components. Two consequences are useful.

First, on a fixed outside assignment with $norm(F)_(2,U)>=4h$, Paley–Zygmund applied to $norm(F)^2$ gives $Pr_U (norm(F)>=2h)>=(9/16) 9^(-d)$, since the fourth moment is at most $9^d$ times the squared second moment. On $A$ we have $f>=1/2$ and on this escape event $f<=1/5$. The independent-copy formula for variance, counting both orders, gives
#numbered($ Pr_U (A) <= J Var_U f, quad J=(1600/81) 9^d. $) <escape>
Second, for $deg V<=D$ and $deg Q<=q$ with $q>=1$, Hölder with exponents $(D+2)/(D+1)$ and $D+2$ gives
#numbered($ norm(V ⊗ Q)_2^2 <= e^2 (2D+3)^q norm(V)_2^2 norm(Q)_2^2. $) <product>
Indeed the squared hypercontractive cost for $V$ is at most $(1+2/(D+1))^D<=e^2$. The pointwise Hilbert tensor product has squared norm $norm(V)^2 norm(Q)^2$ and degree at most the sum of the degrees.

= Packing and cancellation

We prove the recurrence, for each present layer,
#numbered($ M_s <= 10^5 d^3 9^d sqrt(D) min(1,delta_s) + 4 sum_(l>s) p_(s l) M_l. $) <step>
Fix $s>=1$, write $L=L_s$, $r=r_s$, and first remove the $r-1$ sites of largest load $v_(i,s)$ and every set meeting them. This discards less than $L^2/4$ by minimality of $r$. The remaining sites have original load at most $s L^2/r$ since all loads sum to $s L^2$. Call a remaining positive-mass set stable if for every $q>=1$ with $l=s+q<=d$,
#numbered($ sum_(T supset S, abs(T)=l) norm(a_T)^2 <= 2^(q+2) binom(l,s) (L_l/L)^2 w_S. $) <stable>
Count all supersets, including those meeting removed sites. The left sides for fixed $l$ sum to at most $binom(l,s)L_l^2$; hence failures cost at most $2^(-q-2)L^2$, and none if $L_l=0$. Stable mass is at least $L^2/2$. These deletions select sets, not terms to delete from $F$.

*Disjoint restrictions.* Set
$ x=min(r/s,(L/(16h))^(2/s)), quad K=floor(x), quad t=2(D+1). $
When $K>=1$, place the sites in $K$ bins, each time choosing a bin with least current total stable site load. The average load never exceeds $s L^2/K$ and each new site adds at most $s L^2/r<=L^2/K$. Thus every bin has load at most $(s+1)L^2/K$.

While at least $L^2/4$ stable mass remains, some union $U$ of at most $s$ remaining bins contains stable sets of total mass at least $L^2/(4K^s)>=64h^2$. Indeed every remaining set lies in a union indexed by at least one ordered $s$-tuple of remaining bins, repetitions allowed. Remove these bins and all incident sets, losing at most $s(s+1)L^2/K$. Thus the number $m$ of disjoint unions obtained before the remaining mass falls below $L^2/4$ satisfies $m>=K/(4s(s+1))$.

If $K=0$ or $m<t$, then $x<4s(s+1)t+1<=33 d^2 D$. Since $x^(-1/2)<=16 sqrt(d) delta_s$, @step follows from $M_s<=1$. We can likewise assume $delta_s<1$.

*Outside weights.* Divide the $m$ sets into $t$ groups as equally as possible, each of size at least $m/(2t)$, and let $H_a$ be the coordinate union in group $a$. For any weight $W'$ of degree at most $k+s$, each Walsh monomial $X^T$ misses a fraction $rho_T>=1/2$ of these disjoint blocks. Form $V_a$ from $W'$ by retaining only terms missing $H_a$ and dividing each retained coefficient by $rho_T$. Then
$ W'=frac(1,t) sum_a V_a, quad norm(V_a)_2<=2 norm(W')_2. $
By pointwise convexity we can average the bounds for $V_a$ without paying a factor $t$. Fix $a$, write $V=V_a$, and choose $U$ uniformly from its group, independently of the signs. Inside $H_a$ all inclusion probabilities are at most $2t/m$, and $V$ depends only on signs outside $H_a$.

*Live coefficients.* For fixed $U$, let $c^2$ be the stable mass internal to $U$, so $c>=8h$. In the restricted polynomial on $U$, the vector of coefficients at those stable sets, divided by $c$, is
$ (a_S/c)_S + sum_(q=1)^(d-s) Q_q, quad (Q_q)_S=frac(1,c) sum_(T inter U=S, abs(T)=s+q) a_T X^(T without U). $
Each $Q_q$ is a direct sum of outside polynomials of degree $q$. Within a component the outside monomials are distinct, so Parseval and @stable give
#numbered($ norm(Q_q)_2^2 <= 2^(q+2) binom(s+q,s) (L_(s+q)/L)^2. $) <error>
The first vector has norm one. Unless some $norm(Q_q)>=2^(-q-1)$, the displayed vector has norm at least $1/2$. On such good outside assignments Parseval gives $norm(F)_(2,U)>=c/2>=4h$. Apply @escape with $V$ fixed outside $U$, then drop the good-assignment indicator from the variance bound and average over $U$. By @noise the good contribution to $E[norm(V)^2 bb(1)_A]$ is at most
$ J sqrt(3) d sqrt(2t/m) norm(V)_2^2. $
Here $2t/m<=64 D d^2/K$ and $K>=x/2$. Even after the factor four for replacing $W'$ by $V$, this costs at most $10^5 d^3 9^d sqrt(D) delta_s norm(W')_2^2$.

*Failed assignments.* Fix $U$ and $q$, and put $l=s+q$. Keep $A$ in both of the bounds
$ norm(V)^2 bb(1)_A bb(1)_(norm(Q_q)>=2^(-q-1)) <= min(norm(V)^2, norm(2^(q+1) V ⊗ Q_q)^2) bb(1)_A. $
Both weights have degree at most $k+l$. Thus the expectation is at most $M_l$ times the smaller squared RMS. By @product and @error this is at most $p_(s l) M_l norm(V)_2^2$, since
$ 2^(2q+2) e^2 (2D+3)^q 2^(q+2) binom(l,s) <= (128^2 d D)^q. $
Zero higher layers never fail. Summing and averaging proves @step. The estimate uses the same event for the same polynomial throughout, not a small-ball estimate for a normalized error vector.

For $s=0$ and $L_0>0$, the case $2h>=L_0$ is immediate. Otherwise $A$ implies $sum_(q>=1) norm(F_q)/L_0>=1/2$. Use just the failed-assignment argument with $Q_q=F_q/L_0$ and the original weight; @error holds and no packing is needed.

Finally iterate @step. On an increasing path from $s$ to $l$ the product of transition factors $p$ is at most one and at most $B^(2(l-s)) L_l^2/L_s^2$ by telescoping. Summing $4^a$ over paths of length $a$, including the trivial path and all possible endpoints, costs at most $5^d$ by the binomial theorem. This proves @layers. At $h=0$ take positive radii decreasing to zero; the direct costs converge and the event at zero is contained in all the positive-radius events. No detector with a vanishing denominator is needed.

= Sharpness

All examples are scalar. For $W=1$ a normalized sum of an even number $n$ of signs has $beta=n^(-1/2)$ and an atom of order $n^(-1/2)$ at zero. For the radius take the $d$th power of a normalized sign sum. As $n$ tends to infinity its centered and translated RMS at target zero tend to positive constants, by moment convergence, while symmetry and the total influence bound give $beta=O_d (n^(-1/2))$. The limiting small-ball probability at zero is $Pr(abs(G)<=h^(1/d))$ for a standard normal $G$, of order $h^(1/d)$ as $h$ decreases to zero.

*Witness degree at an atom.* Fix $j$ and take $k>=2d$. Put $W=product_(i=1)^k (1+X_i)$ and let $H_r$ be the average of the $binom(k,r)$ Walsh monomials of degree $r$ on these signs. Its squared RMS is $1/binom(k,r)$ and each influence is $r/(k binom(k,r))$. If $j<d$, set $r=d-j$, $N=k^(r+1)$ and take $Y$ to be the sum of all degree-$j$ monomials on $N$ fresh signs divided by $sqrt(binom(N,j))$, including $Y=1$ for $j=0$. Set
$ F=Y(1-H_r). $
Then $R_j^2=1+1/binom(k,r)$, the old influences equal those of $H_r$, and each fresh influence is $j R_j^2/N$. Thus $b_j/R_j$ is of order $k^(-(d-j+1)/2)$, but $F=0$ on the whole support of $W$. If $j=d$ use $F=1-H_d$ instead; then $b_d/R_d=sqrt(d/k)$. These examples force the first exponent in @upper.

*Witness degree at positive radius.* We first construct a Gaussian weight of degree $3m$ putting a fixed fraction of its squared mass within $1/sqrt(m)$ of $a=sqrt(2m)$, for integers $m>=1$. Let $T_N$ be the Chebyshev polynomial $T_N (cos t)=cos(N t)$, and set
$ N=2m+1, quad z=(x-a)/(20 sqrt(m)), quad W(x)=(x/a)^m frac(T_N (z),N z). $
The quotient is polynomial since $N$ is odd; at $z=0$ its value is $(-1)^m$, and the minimum below is interpreted as one. Up to a constant independent of $x$, the weighted Gaussian density is the square of this quotient times $g(x)=exp(m-x^2/2)(x/a)^(2m)$. On each half-line the logarithm of $g$ has maximum zero at $abs(x)=a$ and second derivative $-1-2m/x^2$. Hence $g(x)<=exp(-(abs(x)-a)^2/2)$ and $g$ is bounded below by an absolute positive constant for $abs(x-a)<=1/sqrt(m)$, where the second derivative is bounded in modulus.

For $abs(z)<=1$, $abs(T_N (z))=abs(sin(N arcsin z))$; thus the quotient has modulus at most $min(1,1/(N abs(z)))$ and at least $2/pi$ when $abs(x-a)<=1/sqrt(m)$, since then $N abs(arcsin z)<=pi/2$. Its squared integral in $x$ over $abs(z)<=1$ is $O(sqrt(m)/N)$. For $abs(z)>1$, $abs(T_N (z))<=(2 abs(z))^N$ and $abs(abs(x)-a)>=(20-2 sqrt(2)) sqrt(m) abs(z)$. The product of $g$ and the squared quotient is therefore at most $exp(-100m z^2)$ there. The total integral is $O(1/sqrt(m))$ and the central interval contributes at least a constant times $1/sqrt(m)$, as claimed.

Now take $k=3m$, $S_n=n^(-1/2) sum_(i=1)^n X_i$, weight $W(S_n)$, $F=(S_n-a)^d$ and $h=m^(-d/2)$. For each fixed $m$, the weighted probability tends to the Gaussian one by the central limit theorem on the bounded interval (whose endpoints have zero Gaussian mass) and moment convergence for the denominator. All fixed moments converge by expanding the sign sums and counting pairings. Also $b_j^2<=d R_j^2/n$ by symmetry. For $n>=2d$,
$ c_d a^(d-j) <= R_j <= C_d a^(d-j). $
Indeed terms of degree below $j$ in the ordinary power expansion contribute nothing to this tail, and all powers of $S_n$ up to $d$ have bounded RMS depending only on $d$. For the lower bound each degree-$j$ Walsh coefficient has magnitude at least $binom(d,j) a^(d-j) j! n^(-j/2)$ from the $j$th power alone: higher contributing powers have the same parity and hence the same sign. Sum their squares over the $binom(n,j)$ sets. Consequently $(h/R_j)^(1/d)$ has order $m^(-1+j/(2d))$. Taking $n$ arbitrarily large first removes the influence term while the weighted probability stays bounded below. This forces the second exponent in @upper, without any claim of optimal constants in $d$.

= Relative movement and random restrictions

How often can a polynomial change by a substantial fraction of its own size? We measure each change against its two endpoint values, without choosing a global scale. Write $x[A]$ for $x$ with the signs in $A$ reversed, and set
$ D(a,b)=frac(norm(a-b)^2,norm(a)^2+norm(b)^2), quad D(0,0)=0, quad f_A (x)=D(P(x),P(x[A])). $
Thus $0<=D<=2$. Write $L(x)=sum_i f_({i})(x)$ and $M_epsilon (a,b)=min(1,D(a,b)/epsilon^2)$.

Write $prob^W,E^W$ for probability and expectation after multiplying the joint law by $frac(norm(W(X))^2,E norm(W(X))^2)$. This weights only the starting point: given $X$, all further random choices retain their original laws. As before $deg W<=k$, $u=k+1$, and $W$ can depend on the same signs as $P$. Take $W=1$, $k=0$ for uniform sampling.

*Theorem (relative movement).* Write $A_d=C d^2$, where the absolute $C$ may increase between estimates. For any real Hilbert polynomial of degree at most $d>=1$ on fair signs,
#numbered($ prob^W (L(X)>=K)<=A_d sqrt(u/K) quad (K>0). $) <relative-tail>
Let $B$ be independent of $X$ with $Pr(i in B)<=p$ for every $i$, allowing arbitrary dependence between inclusions. Put $Y=X[B]$. For $0<epsilon<=1$,
#numbered($ E^W M_epsilon (P(X),P(Y)) <= A_d sqrt(u p)/epsilon. $) <relative-cost>
In particular,
#numbered($ prob^W (norm(P(X)-P(Y))>=epsilon max(norm(P(X)),norm(P(Y)))>0) <= A_d sqrt(u p)/epsilon, $) <relative-move>
since on this event $D>=epsilon^2/2$. Here $C$ is absolute and may change. Neither a nonzero variance nor a bound on the influences is required. Constants have zero movement.

For scalar $P$, every coordinate flip that changes the sign of $P$ contributes at least one to $L$, for either fixed convention at zero. Thus @relative-tail also bounds the tail of local threshold sensitivity. The September 25, 2026 preprint #link("https://raw.githubusercontent.com/openai/math/main/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026/main.pdf")[OpenAI, _Average sensitivity of polynomial threshold functions_, Theorem 1 and Corollary 4] treats mean threshold sensitivity and sign changes under independent noise, with linear rather than quadratic dependence on $d$. Here even changes that preserve sign count, and we bound a local tail before averaging. We use the bucketing reduction of Diakonikolas, Raghavendra, Servedio and Tan as presented in §6.1 of that preprint, not the threshold theorem.

More specifically, #link("https://arxiv.org/html/2604.08095v3#S1.Thmtheorem2")[Chang, Slote, Tseng, Volberg and Zhang, arXiv:2604.08095v3, Theorem 1.2] give a sensitivity tail of order at most $(log m)^(K_d)/sqrt(m)$ for $m>=2$. Taking $W=1$ in @relative-tail removes the logarithmic factor. Integrating the resulting bound for $sqrt(L)$ up to $sqrt(2n)$ gives Boolean surface area $E sqrt(s_f)<=A_d log(e n)$ for threshold functions $f$ with local sensitivity $s_f$. Also $E s_f<=sum_(m=1)^n A_d/sqrt(m)<=2A_d sqrt(n)$, weaker in degree than the cited mean bound.

== Transport of the conditional Walsh spectrum

On a cube with live signs $V$ let $c_S$ be the Walsh coefficients, $M_V=E_V norm(P)^2$ and $w_S^V=norm(c_S)^2/M_V$. Here $E_V$ averages the live signs given the exterior; all fractions are zero at zero mass. Define
$ F_V=sum_(S!=emptyset) w_S^V=frac(Var_V P,M_V), quad J_V=sum_S frac(abs(S),d) w_S^V, quad T_V (v)=sum_S ((1+v)^abs(S)-1)w_S^V. $
Let $J(a)=E J_V$ and $U(a,v)=E min(1,T_V (v))$ for independent site choices of rate $a$ and a uniform starting point, independent of $V$.

*Lemma.* Uniformly in the input and output dimensions, for $0<=a<=1$ and $v>=0$,
#numbered($ J(a)<= A_d sqrt(a/d), quad U(a,v)<= A_d sqrt(a v). $) <iid-fraction>
In particular $E F_V<=U(a,1)$. The parameter $v$ lets us pay for all orders of differences at once. We increase the live rate while decreasing $v$ so as to preserve their product. The main difficulty is that the natural identity for this change of rate weights a fiber by its second moment, whereas the conclusion is for uniform points.

*Fractional Fourier estimate on a product.* On a finite product probability space write $g_S$ for the orthogonal component depending on $S$ and centered in each of its coordinates. Degree at most $D$ means only sets of size at most $D$ occur. For a Hilbert-valued $g$ of pointwise norm at most one, with a common positive scalar denominator and a numerator and denominator of degrees at most $D$,
#numbered($ sum_S sqrt(abs(S)) norm(g_S)_2^2<=C D. $) <product-rank>
To see this on fair signs use the argument of Grebennikov cited above. Multiplication by $g$ is a contraction from scalar to vector functions. Its block from Walsh degrees at most $l$ to degrees above $l$ kills the denominator times the scalar space of degree at most $l-D$. Multiplication by the denominator is injective. Thus the squared Hilbert–Schmidt norm of the block is at most the number of sets of sizes in $(l-D,l]$. Sum over $0<=l<n$ and divide by $2^n$ to obtain at most $D$. In Walsh bases the multiplier on $norm(g_S)_2^2$ is the expected positive part of $abs(R △ S)-abs(R)$ for a uniform subset $R$. This is at least $sqrt(abs(S))/(2sqrt(3))$ as in @noise.

For each coordinate draw two independent values from its law, independently across coordinates, and let a fair sign choose one of them. Fixed pairs preserve the degree bound, so apply the fair-sign result and average. The expected squared Walsh coefficient at $T$ is $sum_(S ⊇ T) 2^(-abs(S)) norm(g_S)_2^2$. Indeed in an orthonormal product basis each nonconstant factor is replaced by the half-sum or half-difference of two centered values, each of second moment $1/2$. Different basis products remain orthogonal in expectation, and a constant factor has zero difference. A uniform subset of $S$ has expected square-root size at least $sqrt(abs(S))/2$, proving @product-rank. At common zeros of a nonnegative denominator use value zero, by adding a positive constant to the denominator and taking limits.

*Removing one live site.* Use a ternary product space: independently at each site leave it live with probability $a$, otherwise pin it to a fair sign. Write $V$ for the live set. Let $f$ denote either $J_V$ or $phi(T_V (v))$, where $phi(x)=x/(1+x)$. These are rational functions of the ternary state with both degrees at most $2d$. In fact a monomial contribution to $c_S$ requires that its live intersection be exactly $S$, and multiplies the remaining pinned signs. It uses only the sites in that monomial, hence has degree at most $d$. Use the same observation for $M_V$ and all quadratic sums of coefficients. For the second test, if $T=N/M_V$ use $N/(M_V+N)$.

For every $i$ write $M_(i,±)$ and $f_(i,±)$ for the quantities after pinning $i$ to the indicated sign. Define
$ b_i=bb(1)_(i in V) frac(M_(i,+)-M_(i,-),2 M_V), quad Delta_i f=frac(f_(i,+)-f_(i,-),2). $
Here $b_i$ is zero when $i$ is pinned. The latter difference ignores the current state of $i$. The vector $b$ has a common denominator and degree bounds $2d+1$. Writing $P=P_0+X_i P_1$ on the live cube gives $b_i=2 E ⟨P_0,P_1⟩ /M_V$ there, averaging over the other live signs. Hence pointwise
$ sum_i b_i^2<=4 sum_(S ⊆ V) abs(S) w_S^V=4d J_V<=4d. $
At positive mass, when removing $i$ give the two possible pins probabilities $M_(i,±)/(2M_V)$. At zero mass use fair pins. The difference of this tilted average of $f$ and its fair average is $b_i Delta_i f$. For any level cost $g$ vanishing at zero the tilted average of $sum_S g(abs(S))w_S$ after removal equals $sum_S g(abs(S ∖ {i}))w_S^V$ by Parseval in sign $i$. Consequently, summing the drops from the current value to the tilted averages over $i in V$ gives $J_V$ for the first test. For the second test it gives at least $v partial_v phi(T_V (v))$: use the tangent upper bound for the concave $phi$ and the identity
$ sum_(i in V) sum_(S ∋ i) v(1+v)^(abs(S)-1)w_S^V=v partial_v T_V (v). $

*Cost of the tilt.* For $0<a<=1/2$ we claim
#numbered($ abs(E sum_i b_i Delta_i f)<= C d^(3/2) sqrt(a). $) <tilt-cost>
Let $z_i$ average $b_i$ over state $i$. For any subset $R$ avoiding $i$, project $b_i$ on $R$ in the other coordinates only. The result, the sum of its $R$ and $R union {i}$ components, is supported on the live state of $i$. Its mean over $i$ is $(z_i)_R$. Since that state has probability $a$, orthogonality gives
$ norm((z_i)_R)_2^2=a (norm((b_i)_R)_2^2+norm((b_i)_(R union {i}))_2^2). $
On the other hand $(Delta_i f)_R$ comes only from $f_(R union {i})$, with squared norm at most $norm(f_(R union {i}))_2^2/(1-a)$ since the two pins each have weight $(1-a)/2$ and $(x-y)^2/4 <= (x^2+y^2)/2$. Thus by @product-rank,
$ sum_i sum_(R: i ∉ R) sqrt(1+abs(R))norm((z_i)_R)_2^2<= C a d^2, $
$ sum_i sum_(R: i ∉ R) frac(norm((Delta_i f)_R)_2^2,sqrt(1+abs(R)))<=2 sum_S sqrt(abs(S)) norm(f_S)_2^2<=C d. $
The first estimate uses @product-rank on $b/(2sqrt(d))$ and includes the constant term by Parseval. In the second each nonempty $S$ occurs $abs(S)$ times. Pairing the two arrays gives @tilt-cost.

*Rate inequalities.* For the induction denote the smoothed expectation by $U(a,v)=E phi(T_V (v))$. It lies between half and all of the capped expectation. Differentiating a product of ternary probabilities one coordinate at a time shows that $a partial_a E f$ is the expected sum, over live sites, of the drops to the fair pinned averages. All sums are finite. The tilted drops and @tilt-cost therefore give
$ a J'(a)>=J(a)-C d^(3/2) sqrt(a), quad a partial_a U-v partial_v U>=-C d^(3/2) sqrt(a). $
Fix $alpha=1/4$, $0<h<=1/2$ and $a=(1-alpha)h$. Integrate the lower bounds for the derivatives of $J(t)/t$ and $U(t,a v/t)$ from $a$ to $h$. Their error integrands are $C d^(3/2)t^(-3/2)$ and $C d^(3/2)t^(-1/2)$ respectively. With $B_0=C_1 d^(3/2)>=2$ for a sufficiently large absolute constant, this gives
#numbered($ J(a)<=(1-alpha)J(h)+frac(alpha,4)B_0 sqrt(h), $) <first-step>
$ U(a,v)<=U(h,(1-alpha)v)+frac(alpha,4)B_0 sqrt(h). $

*Finite rate induction.* We have $J(a)<= B_0 sqrt(a)$. Indeed this is immediate for $a>=1/4$ or $a=0$. Below $1/4$ descend from $h=a/(1-alpha)$ using @first-step and $1-alpha+alpha/4<=1-2alpha/3<=sqrt(1-alpha)$. This is finite induction since repeated enlargement of a positive rate eventually reaches $1/4$.

For $d v<=1$, $(1+v)^j-1<=(e-1)j v$ for $j<=d$, so $U(a,v)<=2d v J(a)<=2B_0 sqrt(a d v)$. When $d v>1$ we claim
$ U(a,v)+B_0 sqrt(a)<=5B_0 sqrt(a d v). $
Again start above rate $1/4$, where the claim is immediate. The right side is invariant on passing to $(h,(1-alpha)v)$. The left side does not decrease in this passage: the error is at most $(1/4)alpha B_0 sqrt(h)$, covered by $B_0 (sqrt(h)-sqrt(a))$ since $sqrt(1-alpha)<=1-alpha/2$. If the new parameter crosses into the small range, $1/2<=d(1-alpha)v<=1$, so the bound there pays for both terms. This proves the claim by the same induction, with zero rate immediate. Since $B_0 sqrt(d)=C_1 d^2$, returning from $phi$ to the cap proves @iid-fraction.

*High confidence on a live cube.* For $s>=1$, a scalar threshold after independent restriction at rate $p$ is within uniform error $exp(-2s)$ of a constant except with probability at most $C A_d sqrt(p s)$. Indeed, writing $c=E_V P$, apply sign hypercontractivity at rate $(2s-1)^(-1/2)$ to the centered polynomial with level $j$ multiplied by $(2s-1)^(j/2)$. This gives
$ norm(P-c)_(2s)^2<=sum_(S!=emptyset)(2s-1)^abs(S)norm(c_S)^2<= M_V T_V (2s). $
If $M_V>0$ and $T_V (2s)<=1/16$, then $abs(c)^2> M_V/2$. Markov gives error at most $8^(-s)<=exp(-2s)$ against the sign of $c$. Zero mass is constant. Apply @iid-fraction for the exceptions. The moment estimate uses only fair live signs, not the biased mask. For a gate supported on $b$ sites, mark all its retained sites if it is not within this error of a constant or signed literal. The expected number marked is at most $C b A_d sqrt(s)p^(3/2)$: conditional on retaining a given site, apply the preceding bound to its two fixed slices on the remaining independent mask. If each slice is close to a constant, their union is close to a constant or a signed literal.

*From spectral mass to the local tail.* Suppose $L(x)>=K>=1$. Sample $V$ at rate $1/K$. The sampled sum $sum_(i in V) f_({i})(x)$ has mean at least one and variance at most twice its mean, so reaches $1/2$ with probability at least $1/12$. On each fixed live cube the probability of this last event is at most $C min(1,T_V (4))$. Indeed zero mass is immediate and for $F_V>=1/2$ use the trivial bound. Otherwise the mean has norm at least $sqrt(M_V/2)$, so $norm(P)<sqrt(M_V)/4$ costs $O(F_V)$ by Chebyshev. Else the event requires the sum of squared edge jumps to be at least $M_V/32$. By Parseval its mean is $4M_V sum_S abs(S) w_S^V<=M_V T_V (4)$. Markov and @iid-fraction prove @relative-tail for uniform starts.

== An alternative proof by disjoint jumps

We give a second proof of the unweighted local tail with the weaker factor $C^d$ in place of $A_d$. Its disjoint-mask argument is the one partially formalized below.

We need two estimates. First, for fixed $A$ and a random mask $T$ independent of $X$ with site probabilities at most $eta$,
#numbered($ E abs(f_A (X)-f_A (X[T]))^2 <= C d sqrt(eta). $) <jump-noise>
Add a positive constant to the denominator of $f_A$. The result has sup norm at most two and both degrees at most $2d$. By #link("https://arxiv.org/html/2610.08708v2#S2.Thmlemma1")[Grebennikov, Lemma 2.1], as in the proof of @noise, the sum of squared Walsh coefficients with multiplier $sqrt(abs(S))$ is at most $16 sqrt(3) d$. This persists in the limit as the constant decreases to zero, including at common zeros. The flip multiplier in Parseval is
$ 4 Pr(abs(S inter T) " is odd") <= 4 min(1,eta abs(S)) <= 4 sqrt(eta abs(S)), $
which proves @jump-noise.

Second, for a Hilbert polynomial $Q$ of degree at most $d$ in independent Bernoulli bits with parameters in $[1/4,3/4]$,
#numbered($ E norm(Q)^4 <= 25^d (E norm(Q)^2)^2. $) <jump-fourth>
A centered, variance-one version $Z$ of such a bit has $abs(Z)<=sqrt(3)$. For real $a,b$, expansion gives $E(a+b Z)^4 <= (a^2+5b^2)^2$: the cubic cross term is at most $2a^2 b^2+6b^4$ in modulus and $E Z^4<=3$. For scalar $Q=Q_0+Z Q_1$, conditioning on the other bits and using Minkowski gives $norm(Q)_4^2<=norm(Q_0)_4^2+5 norm(Q_1)_4^2$. Iteration weights each squared coefficient in the standardized product basis by $5^abs(S)$. Apply Minkowski once more to the squared components for the Hilbert case.

For this alternative proof take $W=1$, $k=0$. Put
$ H=32 dot 9^(2d), quad rho=(8d dot 25^d)^(-1), quad R=ceil(80d/rho). $
Assume $K>=2R H$, since $sqrt(2R H)<=C^d$. Independently label each site with label $j$ of probability $q=H/K$ for each $1<=j<=R$, leaving it unlabeled with the remaining probability. Write $G_j$ for the sites with label $j$. For each group independently pick a uniform node $t_j$ from $d$ equally spaced points spanning $[1/4,3/4]$ (use $1/2$ for $d=1$). Thin $G_j$ to $A_j$ by retaining sites independently at rate $t_j$, independently between groups given the labels and rates. All choices are independent of $X$.

*Claim.* For every fixed $x$ with $L(x)>=K$ and each $j$,
#numbered($ Pr(f_(A_j)(x)>=1/5)>=rho. $) <sparse-jump>
Indeed the sum of the local weights $f_({i})(x)$ over $G_j$ has mean $mu=q L(x)>=H$ and variance at most $2mu$. By Chebyshev it is at least $H/2$ with probability at least $1/2$. Fix such a group $G$ and put $a=P(x)$. Then
$ sum_(i in G) norm(P(x[{i}])-a)^2 >= (H/2) norm(a)^2, $
and the left side is positive even when $a=0$, because the group has positive weight.

For a Bernoulli-$t$ subset $A$ of $G$ define the direct sum $g(t)=(g_i (t))_(i in G)$ by
$ g_i (t)=E[P(x[A union {i}])-P(x[A without {i}])]. $
Taking the discrete derivative removes one bit from each surviving multilinear monomial, so $g$ has degree at most $d-1$ in $t$. The preceding sum is $norm(g(0))^2$. At some node $t$ we have $norm(g(t))>=9^(-(d-1)) norm(g(0))$. Indeed for $m=d-1>0$ the sum of absolute Lagrange coefficients at zero is at most
$ sum_(i=0)^m frac((3m/2)^m,i! (m-i)!) = (3m)^m/m! <= (3e)^m; $
for $m=0$ it is one.

At that node $Q=P(x[A])-a$ has first-level standardized coefficients $sqrt(t(1-t)) g_i (t)$. Hence
$ E norm(Q)^2 >= (3/16) 9^(-2(d-1)) norm(g(0))^2 >= 2 norm(a)^2. $
The expectation is positive. By @jump-fourth and Paley–Zygmund, with probability at least $1/(4 dot 25^d)$ the squared jump is at least half its expectation. Then $norm(Q)>=norm(a)$ and $Q!=0$, so $norm(a)^2+norm(a+Q)^2<=5 norm(Q)^2$. Including the probabilities $1/2$ for the group and $1/d$ for the node proves @sparse-jump.

== Comparing jumps on a second cube

Fix $x$ and the disjoint masks. For a uniform subset $z$ of $[R]$ put $T_z=union_(j in z) A_j$, $h(z)=P(x[T_z])$ and $F_j (z)=f_(A_j)(x[T_z])$. Disjointness gives $deg h<=d$. Toggling $j$ in $z$, denoted by $z[j]$, exchanges the two endpoints of $F_j (z)=D(h(z),h(z[j]))$. Hence by symmetry and Parseval,
$ sum_j E_z norm(h(z))^2 F_j (z) = 1/2 sum_j E_z norm(h(z))-h(z[j])^2 <= 2d E_z norm(h(z))^2. $
This weights the jumps by the squared size of the polynomial without requiring any pointwise lower bound on that size.

Let $N$ count the indices with $F_j (emptyset)>=1/5$. If $h$ vanishes identically then $N=0$. Otherwise under the density $norm(h)^2/E_z norm(h)^2$, all but at most $40d$ indices have mean $F_j<=1/20$. For each such index the event $F_j<=1/10$ has weighted probability at least $1/2$, hence uniform probability at least $1/(4 dot 25^d)$ by Cauchy–Schwarz and @jump-fourth. If the index contributes to $N$, the squared change on this event is at least $1/100$. Thus pointwise
$ N <= 40d + 400 dot 25^d sum_j E_z abs(F_j (z)-F_j (emptyset))^2. $
For $L(x)>=K$, averaging over the masks gives $E N>=rho R$ by @sparse-jump, and $40d<=rho R/2$. Average over $X$ on this event, dropping its indicator only from the nonnegative error term:
$ (rho R/2) Pr(L(X)>=K) <= 400 dot 25^d sum_j E abs(f_(A_j)(X[T_z])-f_(A_j)(X))^2. $

In the $j$th summand delete $j$ from $z$ by toggle invariance, then condition only on $(G_j,A_j)$. This fixes the detector but leaves the other groups random. The remaining mask is independent of $X$, misses $G_j$ and has inclusion probabilities elsewhere at most $(R-1)q/(1-q)<=2R q$ by the label law. Thus @jump-noise bounds each summand by $C d sqrt(2R q)$. Substituting $q=H/K$ proves the weaker version of @relative-tail since $25^d d sqrt(R H)/rho<=C^d$.

== Weighting the starting point

We now return to the sharper uniform bound proved using @iid-fraction.

Independently retain each site in a random set $G$ with probability $t=1/(2u)$. In the Walsh expansion of $W$ keep the terms missing $G$ and divide each retained coefficient by $(1-t)^abs(S)$, calling the result $V_G$. It depends only on signs outside $G$, with
$ E_G V_G=W, quad norm(V_G)_2 <= (1-t)^(-k) norm(W)_2 <= 2 norm(W)_2, $
where here $E_G$ averages over the choice of set. Put $L_G=sum_(i in G) f_({i})$. At fixed $x$ with $L(x)>=K$, its mean is $t L(x)$ and variance at most $2t L(x)$. Thus the bad event $L_G (x)<t K/2$ has probability at most $8/(t K)$. Split $E_G V_G (x)$ into good and bad parts. By Cauchy–Schwarz on each part,
$ norm(W(x))^2 <= 2 E_G[ norm(V_G (x))^2 bb(1)_(L_G (x)>=t K/2)] + 16/(t K) E_G norm(V_G (x))^2. $
Average on $L>=K$ and drop that restriction on the right. Given $G$ and the outside signs, $L_G$ is precisely the local sum on the restricted cube and $V_G$ is fixed. The unweighted tail bounds the good term by $2A_d sqrt(2/(t K)) E_G norm(V_G)_2^2$. For $t K>=1$ this proves @relative-tail after including the bad term and normalizing; otherwise the trivial bound suffices.

== Capped costs and comparison of endpoint laws

Integrating @relative-tail from zero to $n$ at thresholds $epsilon^2 t$ gives
#numbered($ E^W sum_i M_epsilon (P(X),P(X[{i}])) <= E^W min(n,L(X)/epsilon^2) <= 2A_d sqrt(u n)/epsilon. $) <local-cost>
To compare endpoint laws we realize this capped cost up to absolute factors as a squared Hilbert distance. For $a!=0$ use the unit vector $v(a)(t)=sqrt(2) a exp(-t norm(a)^2)$ in Hilbert-valued $L^2 ([0,infinity))$ and give $v(0)$ a new orthogonal unit direction. Integration gives $⟨v(a),v(b)⟩=1-D(a,b)$ in all cases. Put $m=ceil(epsilon^(-2))$ and let $Phi(a)$ be the $m$-fold tensor power of $(1 ⊕ v(a))/sqrt(2)$. Then
$ norm(Phi(a)-Phi(b))^2=2[1-(1-D(a,b)/2)^m] asymp M_epsilon (a,b), $
by $1-exp(-m s)<=1-(1-s)^m<=min(1,m s)$ for $0<=s<=1$. Only the span of finitely many image vectors is needed.

Put $g(x)=W(x) ⊗ Phi(P(x))$. For a pair $x,y$ write $r=⟨Phi(P(x)),Phi(P(y))⟩$ and $Delta g=g(x)-g(y)$, and similarly for $W$. We have $0<=r<=1$ and
$ norm(Delta g)^2 = r norm(Delta W)^2 + (1-r)(norm(W(x))^2+norm(W(y))^2). $
Thus the energy controls the cost weighted at the starting point alone. Conversely, summing over single flips and averaging uniformly, the first term costs at most $4k norm(W)_2^2$ by Parseval and the second is bounded using symmetry and @local-cost. Hence
$ E sum_i norm(g(X)-g(X[{i}]))^2 <= (4k+A_d sqrt(u n)/epsilon) norm(W)_2^2. $
This unnormalized form also holds for the zero weight.

Take $0<p<=1/4$, $u p<=1$, and $b=floor(1/p)$. Independently assign each site a uniform bucket $c(i)$ in $[b]$ and a fair sign $a_i$. Substitute $x_i=a_i z_(c(i))$ on $b$ fair signs; multilinearization preserves the degree bounds on both $P$ and $W$. Apply the last display on this cube, divide by $b$ and average. Toggling a uniform bucket gives independent flips of rate $1/b$ since conditional on the bucket chosen the membership indicators are independent with this same rate. The initial point is uniform even given all bucket assignments, the chosen bucket and $z$, by the signs $a_i$. Thus the substituted squared RMS averages to $norm(W)_2^2$. Since $k/b<=2u p<=2 sqrt(u p)$, for this independent flip mask $B_0$ we get
#numbered($ E norm(g(X)-g(X[B_0]))^2 <= A_d sqrt(u p) norm(W)_2^2/epsilon. $) <bucket-cost>
For any Hilbert function $g$ the energy on the left is comparable to
$ sum_S min(1,p abs(S)) norm(hat(g)(S))^2, $
since its Walsh multiplier is $2[1-(1-2/b)^abs(S)]$ and $p<=1/b<=2p$. For $B$ in the theorem the multiplier is at most $4 min(1,p abs(S))$ as in @jump-noise. The lower bound on the energy in terms of the starting weight now proves @relative-cost and @relative-move. For $p>1/4$ or $u p>1$ boundedness suffices, and for $p=0$ nothing changes.

*Dirichlet comparison.* More generally, suppose both $X,Y$ are uniform on the cube and for every real function $f$,
#numbered($ E abs(f(X)-f(Y))^2 <= A p sum_i Inf_i (f) $) <dirichlet-pair>
with an absolute constant $A$. Then @relative-cost and @relative-move still hold, with constants depending only on $A$. Indeed @dirichlet-pair extends componentwise to Hilbert functions. For $0<p<=1/4$ split $g$ into Walsh degrees at most $1/p$ and the remaining degrees. For the low part use @dirichlet-pair and $sum_i Inf_i (f)=sum_S abs(S) abs(hat(f)(S))^2$. For the high part uniformity of both endpoints bounds its energy by four times its squared RMS. Squaring the sum costs at most a factor two, so the total energy is at most
$ 2 max(A,4) sum_S min(1,p abs(S)) norm(hat(g)(S))^2. $
This compares it to independent flips as above without assuming the endpoint law is diagonal in the Walsh basis. For $p=0$ apply @dirichlet-pair to each coordinate.

*Outside-dependent choices.* For each set $U$ let $w_U>=0$ depend only on the outside signs $x_(U^c)$, with
$ sum_U w_U (x_(U^c))=1, quad sum_(U: i in U) w_U (x_(U^c))<=p quad "for every" x,i. $
Choose $U$ with these probabilities given $X$. Under the original law, conditional on $U$ and the outside, the live signs are uniform. Keep the outside fixed and use any coupling of two uniform live vectors for the endpoints. The second endpoint is again uniform by the same mixture formula. The conditional energy is at most $4 Var_U f$ by subtracting the common mean. With $Var_i$ denoting variance over site $i$, cube Poincaré on the live signs (each nonconstant Walsh term is counted at least once) gives
$ E abs(f(X)-f(Y))^2 <= 4 sum_U E[w_U Var_U f] <= 4 E sum_i (Var_i f) sum_(U: i in U) w_U <= 4p sum_i Inf_i (f). $
Here the weights pass through live averaging precisely because they depend only on the outside.

Average site rates do not suffice. For odd $n$ take $P=sum_i X_i$, propose a uniform singleton ${i}$ independently, and accept it exactly when $sum_(j!=i) X_j=0$; otherwise take the empty set. These are outside-dependent weights, with average rate per site $p=n^(-1) Pr(sum_(j!=i) X_j=0) asymp n^(-3/2)$. Flipping the accepted site takes $P$ from $1$ to $-1$ or conversely. The movement probability at $epsilon=1$ is $n p asymp n^(-1/2)$, larger in order than $sqrt(p)$. Fresh resampling halves this probability.

== Resampling and modal restrictions

*Arbitrary product laws.* Let the coordinates be independent real variables with arbitrary laws. Choose $U$ using the outside-dependent probabilities above, now evaluated on the original coordinates, and resample those coordinates independently from their original laws. Then @relative-cost and @relative-move hold for every Hilbert polynomial of total degree at most $d$, without moment hypotheses on $P$. For polynomial weights of total degree at most $k$ require only $0<E norm(W)^2<infinity$. Draw two independent copies per coordinate and use independent fair signs to select one from each pair. Switching the selections on $U$ gives the stated joint law before weighting. Conditional on all pairs, each selected value is affine in its sign, so both degree bounds persist. The choice probabilities on the selector cube still depend only on the outside signs. The unused copies are independent of the selected values and the random choice given those values. Apply the outside-dependent comparison with reversal of every live sign, multiplied through by the conditional squared RMS of $W$ (trivial when zero), average, then normalize.

The same proof works on arbitrary independent coordinate spaces when $P,W$ are measurable sums of functions of at most $d,k$ coordinates respectively. It also gives @relative-tail with
$ L(x)=sum_i E_(Y_i) D(P(x),P(x_(-i),Y_i)), $
where $Y_i$ are independent fresh coordinates and the notation means replacement at $i$. Indeed the random sum before averaging over the replacements is the local sum on the selector cube. Given $x$ its variance is at most $2L(x)$, so if $L(x)>=K>=16$ it reaches $K/2$ with probability at least one half. This conditional statement is unaffected by the weight on $x$. Smaller $K$ are trivial.

*Modal restrictions on signs.* For the outside-dependent choice above (including independent masks), let $c$ and $sigma^2$ be the mean and mean squared distance to the mean of $P$ under the *uniform* law on the live signs. Only the probability of encountering such a restriction is weighted. For every $lambda>=0$,
#numbered($ prob^W (sigma>0, norm(c)<=lambda sigma) <= C^d (1+lambda) sqrt(u p). $) <relative-modal>
Fix a starting point $x$ and a restriction as in the event. Draw $Y$ uniformly on its live cube. The jump $J=norm(P(Y)-P(x))$ has mean square $H^2=sigma^2+norm(P(x)-c)^2>0$. By @jump-fourth and Paley–Zygmund, $J>=H/2$ with probability at least $1/(4 dot 25^d)$. Then $norm(P(x))<=(lambda+1)H$ and $norm(P(Y))<=norm(P(x))+J$, so the movement event holds for $epsilon=1/(2lambda+3)$. This works for every starting point, even though its conditional law need not be uniform after weighting. Apply @relative-move to fresh live resampling.

This last conclusion need not hold for general product laws. Take $P$ to be the sum of $n>=2$ independent $"Bernoulli"(1/n)$ variables with a uniform singleton live set. The outside is all zero with probability $(1-1/n)^(n-1)$. Then $norm(c)=1/n<=sigma$, whereas $p=1/n$.

== Independent selections and arbitrary submasks

For independent site selections we can improve the degree dependence of @relative-modal. If each site enters $V$ independently with probability $p$, then
#numbered($ prob^W (F_V >= tau) <= A_d sqrt(u p/tau) quad (0<tau<=1). $) <iid-modal>
Take $tau=1/(1+lambda^2)$ for the claimed improvement. This distinction is necessary. Take $2^d$ disjoint blocks of $d$ bits each and let $P$ count all-positive blocks. Leave one uniform whole block live, so the marginal is $2^(-d)$. With probability $(1-2^(-d))^(2^d-1)>=1/e$ no other block is all positive. Then $F_V=1-2^(-d)$. Thus even an input-independent mask with correlated inclusions can require a factor of order $2^(d/2)$ at $tau=1/2$.

*Proof for uniform starts.* Since $T_V (1/tau)>=F_V/tau$, this is immediate from @iid-fraction. The comparison below transfers the event to weighted starts.

*Starting weights for independent selections.* Suppose $0<=f_V<=1$ is a test unchanged if one first pins any subset of the exterior, and $E f_V<=B sqrt(p)$ for all polynomials on all such cubes and all rates, with $B>=1$. Enlarge $V$ to $G$ by adding each other site independently at rate $t=1/(2u)$. Use the outside polynomial $V_G$ from the weighting argument above. Pointwise $E[V_G | V]=E_V W$, and $E norm(W-E_V W)^2<=k p norm(W)_2^2$ by Parseval. Thus
$ E [norm(W)^2 f_V] <= 2k p norm(W)_2^2+2 E [norm(V_G)^2 f_V]. $
Given $G$, the sites in it belong to $V$ independently at rate $p/(p+(1-p)t)<=p/t$. The weight $V_G$ is fixed given the exterior and has mean squared norm at most $4 norm(W)_2^2$. This proves $E^W f_V<=C B sqrt(u p)$, using boundedness if $u p>1$. This proves @iid-modal. In @iid-fraction apply the comparison to $J_V$ and, for $d v>=1$, to the capped test. For $d v<1$ use $min(1,T_V (v))<=(e-1)d v J_V$ directly.

*An exact jump anywhere on a random cube.* Draw a set $U$ independently of the signs. Suppose $Pr(T ⊆ U)<=∏_(i in T) p_i$ for every $T$, with $0<=p_i<=1$, $p=max_i p_i$ and $kappa=sum_i p_i$. Write $J_B=norm(P(X[B])-P(X))$. We have
#numbered($ prob^W (exists B ⊆ U: J_B >= norm(P(X)), quad J_B>0) <= A_d sqrt(u kappa p). $) <all-jumps>
This bounds nonconstancy of a scalar threshold on the whole live cube, not just disagreement with one completion. For instance, independently choosing one uniform site from each of $b$ disjoint blocks of minimum length $l$ costs at most $A_d sqrt(u b/l)$.

Suppose $kappa>=1$. At fixed $x$ let $a(x)$ be the chance of the event over $U$. If $a(x)>=beta>0$, retain successful masks of size at most $l=ceil(4(kappa+log(2/beta)))$, of total probability $gamma>=beta/2$ by $E exp(abs(U))<=exp((e-1)kappa)$. Independently sample $V$ at rate $q=C l p/beta$, where $C$ is a sufficiently large absolute constant. If $q>1$ use the trivial tail bound instead. Give each retained mask $U$ weight $w_U=prob(U) q^(-abs(U)) bb(1)_(U ⊆ V)$, writing $prob(U)$ for its original atom mass; give other masks zero. Put
$ A=sum_U w_U, quad J=sum_(T!=emptyset) (sum_(U ⊇ T) w_U)^2. $
Then $E A=gamma$ and
$ Var A<=E J<=gamma ((1+2p/q)^l-1)<=gamma^2/100. $
For a pair with intersection size $i$ the factor in $E J$ is $q^(-i)(2^i-1)$, between $q^(-i)-1$ and $(2/q)^i-1$. For the upper bound fix the first retained mask, drop retention on the second and expand by the inclusion hypothesis.

Write $P(x[B])-P(x)=sum_(emptyset != T ⊆ B) a_T (x)$ by polynomial expansion in the flip indicators. With probability at least half, $A>=gamma/2$ and $J<=gamma^2/4$. The weighted sum over retained $U$ of $sum_(emptyset != T ⊆ U) norm(a_T (x))$ is then positive, at least $A norm(P(x))$ and by Cauchy–Schwarz at most $sqrt(J Z_V)$, where
$ Z_V=sum_(emptyset != T ⊆ V) norm(a_T (x))^2. $
Thus $Z_V>0$ and $Z_V>=norm(P(x))^2$. For fixed $V$ and exterior, write $c_S$ for the Walsh coefficients on $V$. Each nonempty $T$ picks out the terms containing $T$ with multiplier $(-2)^abs(T)$. Hence
$ E_V Z_V=sum_(S!=emptyset) (5^abs(S)-1) norm(c_S)^2 = M_V T_V (4). $
By the same Chebyshev and Markov argument as for the local tail, the uniform probability of this trigger on each live cube is at most $C min(1,T_V (4))$. Apply @iid-fraction and the starting-weight comparison to the trigger to get $prob^W (a(X)>=beta)<=C A_d sqrt(u q)$. Integrate from zero to one, using $∫_0^1 sqrt(l/beta) d beta<=C sqrt(kappa)$. If $0<kappa<1$ condition on nonemptiness of probability $v$; parameters $p_i/v$ suffice if $v>p$, and otherwise $v<=p<=sqrt(kappa p)$. At zero mass there is nothing to prove.

== Joint sharpness

Take $n=2N$, $0<=k<=n$, $S=sum_i X_i$ and let $e_j$ be the sum of the degree-$j$ Walsh monomials. We construct a weight concentrating on a band about zero. Put $l=floor(k/4)$ and
$ W=sum_(r=0)^l (-1)^r frac(binom(N,r),binom(2N,2r)) e_(2r), quad A=E W^2=sum_(r=0)^l frac(binom(N,r)^2,binom(2N,2r)). $
Here $deg W<=k$ and the identity is Parseval. By Stirling’s formula each summand of $A$ is comparable to $1/sqrt(r+1)$ since $r<=N/2$, so $A asymp sqrt(u)$. At $S=0$ we have $W=A$ by extracting coefficients of $(1-z^2)^N$.

In fact $W>=A/2$ throughout $abs(S)=2m<=c_0 sqrt(N/u)$ for a small absolute $c_0>0$. By symmetry take $S=2m$ and extract coefficients of $(1-z^2)^(N-m)(1+z)^(2m)$:
$ (-1)^r e_(2r)=sum_(s=0)^r (-1)^s binom(2m,2s) binom(N-m,r-s). $
After division by $binom(N,r)$ the leading term is at least $1-m r/N$ by a union bound for a uniform $r$-set avoiding $m$ sites. The remaining terms have total modulus at most
$ sum_(s>=1) frac(1,(2s)!) (frac(4m^2 r,N-r+1))^s, $
by replacing $N-m$ with $N$ and comparing successive binomial coefficients. Since $r<=min(k/4,N/2)$, the base is at most $2m^2 u/N$ and $m r/N<=m^2 u/N$. Thus the normalized coefficient is at least $1/2$ for small enough $c_0$, as claimed. Each layer in the band has uniform mass comparable to $1/sqrt(n)$ by Stirling. Counting just these layers gives, for $h>=0$,
$ prob^W (abs(S)<=h) >= c_1 min(1,(1+h) sqrt(u/n)) $
with absolute $c_1>0$.

Take $P=S$ and resample a uniform singleton, so $p=1/n$. At $S=0$ every local term equals one, giving sharpness of @relative-tail at $K=n$. For $epsilon<=1/2$ an actual flip with $abs(S)<=1/epsilon$ suffices for movement, since $epsilon(1/epsilon+2)<=2$. For $epsilon>1/2$ use an actual flip at zero. The flip probability given $X$ is $1/2$, so movement has probability at least a constant times $min(1,sqrt(u p)/epsilon)$, forcing the same order for the capped cost. Finally use $P=S+1$ for @relative-modal. Here $sigma=1$ and selecting a positive sign gives live mean $S$. On $0<=S<=lambda$ this selection has conditional probability at least $1/2$. Symmetry of the weight and the band bound give the matching lower bound of order $min(1,(1+lambda) sqrt(u p))$.

For any prescribed $0<p<=1$ use $n=2 ceil(1/(2p))$ and the degree budget $min(k,n)$. Then $p/3<=1/n<=p$, and when $k>n$ the movement and modal lower bounds already have constant order.

#heading(numbering: none)[Formal verification: partial]

`StablePack.disjoint_packing` proves the finite selection of disjoint restrictions from the mass and load bounds. `StablePack.grouped_packing` groups them with the lower bound $64h^2$ on internal mass and controls how many groups a monomial misses. In `RadiusCascade.lean`, `layers` sums the recurrence @step. `upper_witness` deduces the two exponents in @upper, including at radius zero, from the recurrence for positive radii and the stated scalar conditions on the layers, loads and masses. The dimension-free constant is bounded in `C_bound`. These proofs do not yet derive the recurrence for Hilbert polynomials. The Fourier and noise estimates, stability and cancellation argument, passage to the polynomial weights and sharpness constructions remain paper proofs.

`JumpCharge.lean` treats the second cube. `Poly.shift` preserves degree under grouped flips. `Poly.estimates` proves the edge energy and fourth moment bounds on fair signs. `weighted_identity` and `jump_count` prove the identity and pointwise charge, including common zeros. For any finite mask sampler satisfying @sparse-jump and $40d<=rho R/2$, `second_cube` gives the averaged inequality immediately before deletion of the tested label. `test_delete` proves that deletion leaves the detector unchanged.

In `JumpModal.lean`, `modal_escape` uses the actual uniform completions of the live signs. It proves the probability lower bound $1/(4 dot 25^d)$ at each fixed starting point on the event in @relative-modal. `modal_prob_le` averages this comparison for arbitrary nonnegative starting weights and mask probabilities. `modal_of_relative_movement` deduces @relative-modal with constant $(300C)^d$ from @relative-move for fresh resampling. In `SpectralThinning.lean`, `tilt_identity` proves Parseval under mass-biased pinning for arbitrary Walsh coefficients, including zero mass. `singleton_J` and `singleton_transport` prove the summed one-site losses for the first moment and the smoothed generating function, the latter with the actual derivative in $v$. In `TernaryDerivative.lean`, `mul_deriv_ternaryMean_fair` proves the rate derivative identity with fair pins, including both endpoints. In `SpectralTransport.lean`, `first_bound` and `capped_bound` prove the finite rate induction from the two increment inequalities, the unit bounds, zero-rate identities and the small-parameter estimate. In `SignedPairing.lean`, `polynomial_tilt_cost` proves the signed pairing for the mass biases of a Hilbert polynomial, assuming the two fractional Fourier estimates. It includes the ternary projections, live-state identity, pin contrast and pointwise bias bound. The fractional Fourier bounds themselves, the identification of successive restrictions and passage to the two increments, the exact submask bound, sparse jump estimate, random-label conditioning, polynomial change of density, transfer to general masks and matching examples remain paper proofs.
