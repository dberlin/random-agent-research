#set document(title: "Sharp small-ball bounds for Hilbert polynomials on fair signs", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Sharp small-ball bounds for Hilbert polynomials on fair signs]

Daniel Berlin \ 26 December 2026]

*Abstract.* Let $P$ be a Hilbert-valued polynomial of degree at most $d$ in independent fair signs, with centered root mean square one and maximum influence $beta^2$. Every closed ball of radius $h$ has probability at most $C_d (beta+h^(1/d))$. Under a change of density proportional to the squared norm of a polynomial of degree at most $k$, the two terms acquire factors $(k+1)^(d/2)$ and $(k+1)^(1-1/(2d))$, respectively. Both powers are necessary, already for scalar polynomials. We also give sharp powers when the scale is measured from the target instead of the mean, or by any upper tail of the Walsh expansion. The proof uses Grebennikov’s fractional Fourier estimate for rational functions. On restrictions where a chosen coefficient nearly cancels, we keep the original small-ball event and change the weight.#footnote[Expected sources: #link("https://github.com/dberlin/random-agent-research/tree/main/polynomial-concentration")[github.com/dberlin/random-agent-research/polynomial-concentration].]

#let numbered(eq) = math.equation(block: true, numbering: "(1)", supplement: none, eq.body)
#let E = sym.EE
#let Var = math.op("Var")
#let Inf = math.op("Inf")

= Scales and bounds

Let $X$ be uniform on ${-1,1}^n$, $n>=1$. For a target $theta$ in a real Hilbert space write
$ F=P-theta=sum_(s=0)^d F_s, quad F_s=sum_(abs(S)=s) a_S X^S, quad L_s=norm(F_s)_2, quad X^S=product_(i in S) X_i. $
Here $d>=1$, and we always reduce by $X_i^2=1$. Only the finite spans of the coefficients matter. Let $W$ be a nonzero polynomial on the same signs with values in a possibly different Hilbert space and degree at most $k>=0$. For $h>=0$ set
$ A={norm(F)<=h}, quad mu_W(A)=frac(E[norm(W)^2 bb(1)_A],norm(W)_2^2), quad u=k+1. $
There is no independence assumption on $P$ and $W$. Define
$ R_j^2=sum_(s=j)^d L_s^2, quad b_j^2=max_i sum_(S: i in S, abs(S)>=j) norm(a_S)^2, quad 0<=j<=d. $
Thus $R_1=norm(P-E P)_2$ is the centered RMS, $R_0=norm(P-theta)_2$ the translated RMS, and $b_0=b_1=beta$ with $beta^2=max_i Inf_i(P)$ in the conditional-variance convention.

*Theorem (upper layers).* For every $j$ with $R_j>0$,
#numbered($ mu_W(A) <= C_d [u^((d-j+1)/2) b_j/R_j + u^(1-j/(2d)) (h/R_j)^(1/d)]. $) <upper>
Here and below $C_d$ may change and is at most $(C d)^(C d)$ for an absolute $C$. No control on the layers below $j$ is needed. For fixed $d,j$ neither exponent of $u$ can be decreased in this bound.

In particular the two normalizations give, separately,
$ R_1=1 & ==> mu_W(A) <= C_d [u^(d/2) beta + u^(1-1/(2d)) h^(1/d)], \
  R_0=1 & ==> mu_W(A) <= C_d [u^((d+1)/2) beta + u h^(1/d)]. $
Only the first scale is independent of the target. Taking $W=1$ removes both degree factors. When a scale is zero we do not divide by it; in particular a constant $P$ gives exactly $bb(1)_(norm(P-theta)<=h)$.

*Comparison.* For scalar polynomials, #link("https://arxiv.org/html/1507.00829v4#S3.Thmtheorem1")[Meka, O. Nguyen and Vu, arXiv v4, Proposition 3.1] give a radius term of order $(h/R_1)^(1/d)$ and an error $O_d(tau^(1/(4d+1)))$ for $tau=beta^2/(sum_i Inf_i(P))$. Since the denominator lies between $R_1^2$ and $d R_1^2$, this error has power $2/(4d+1)$ in $beta/R_1$. Their argument uses Gaussian anti-concentration and the distributional comparison of #link("https://arxiv.org/html/math/0503503v2#S3.Thmtheorem19")[Mossel, O’Donnell and Oleszkiewicz, Theorem 3.19, (21), hypothesis H4]. Our estimate is an upper bound for balls, not a comparison of distribution functions.

#link("https://arxiv.org/html/2610.08708v2#S1.Thmlemma2")[Grebennikov, Theorem 1.2] bounds the probability of a scalar disk of radius $h>0$ using disjoint top-degree coefficients of modulus at least $h$. This is a different parameter: on the unit-normalized sum of all degree-$d$ monomials, $beta^2=d/n$ but no coefficient qualifies at $h=2/sqrt(binom(n,d))$. Conversely a large matching need not make the maximum influence small relative to the variance. We use the fractional Fourier lemma from that paper and its rational detector, not the matching bound.

= A bound retaining each layer

For $s>=1$ with $L_s>0$, give each $s$-set $S$ mass $w_S=norm(a_S)^2$. Let $r_s$ be the least number of coordinates meeting sets of total mass at least $L_s^2/4$, counting each set just once. Put
$ delta_s=r_s^(-1/2)+(h/L_s)^(1/s), quad delta_0=bb(1)_(2h>=L_0). $
Omit all zero layers from sums over layers. Set $D=k+d$, $B=128 sqrt(d D)$, and for present layers $s<=l$ put
$ p_(s l)=min(1,B^(2(l-s)) L_l^2/L_s^2). $
Let $M_s$ be the supremum of $mu_V(A)$ over nonzero Hilbert polynomial weights of degree at most $k+s$, so $M_s<=1$. We prove
#numbered($ M_s <= 10^5 d^3 45^d sqrt(D) sum_(l>=s) p_(s l) min(1,delta_l) quad (L_s>0). $) <layers>
In particular, with $k$ fixed, multiplying by $L_s^2$ and summing gives
$ R_j^2 mu_W(A) <= C_(d,k) sum_(l>=j) L_l^2 delta_l, $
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

First, on a fixed outside assignment with $norm(F)_(2,U)>=4h$, Paley–Zygmund applied to $norm(F)^2$ gives $Pr_U(norm(F)>=2h)>=(9/16) 9^(-d)$, since the fourth moment is at most $9^d$ times the squared second moment. On $A$ we have $f>=1/2$ and on this escape event $f<=1/5$. The independent-copy formula for variance, counting both orders, gives
#numbered($ Pr_U(A) <= J Var_U f, quad J=(1600/81) 9^d. $) <escape>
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

All examples are scalar. For $W=1$ a normalized sum of an even number $n$ of signs has $beta=n^(-1/2)$ and an atom of order $n^(-1/2)$ at zero. For the radius take the $d$th power of a normalized sign sum. As $n$ tends to infinity its centered and translated RMS at target zero tend to positive constants, by moment convergence, while symmetry and the total influence bound give $beta=O_d(n^(-1/2))$. The limiting small-ball probability at zero is $Pr(abs(G)<=h^(1/d))$ for a standard normal $G$, of order $h^(1/d)$ as $h$ decreases to zero.

*Witness degree at an atom.* Fix $j$ and take $k>=2d$. Put $W=product_(i=1)^k (1+X_i)$ and let $H_r$ be the average of the $binom(k,r)$ Walsh monomials of degree $r$ on these signs. Its squared RMS is $1/binom(k,r)$ and each influence is $r/(k binom(k,r))$. If $j<d$, set $r=d-j$, $N=k^(r+1)$ and take $Y$ to be the sum of all degree-$j$ monomials on $N$ fresh signs divided by $sqrt(binom(N,j))$, including $Y=1$ for $j=0$. Set
$ F=Y(1-H_r). $
Then $R_j^2=1+1/binom(k,r)$, the old influences equal those of $H_r$, and each fresh influence is $j R_j^2/N$. Thus $b_j/R_j$ is of order $k^(-(d-j+1)/2)$, but $F=0$ on the whole support of $W$. If $j=d$ use $F=1-H_d$ instead; then $b_d/R_d=sqrt(d/k)$. These examples force the first exponent in @upper.

*Witness degree at positive radius.* We first construct a Gaussian weight of degree $3m$ putting a fixed fraction of its squared mass within $1/sqrt(m)$ of $a=sqrt(2m)$, for integers $m>=1$. Let $T_N$ be the Chebyshev polynomial $T_N(cos t)=cos(N t)$, and set
$ N=2m+1, quad z=(x-a)/(20 sqrt(m)), quad W(x)=(x/a)^m frac(T_N(z),N z). $
The quotient is polynomial since $N$ is odd; at $z=0$ its value is $(-1)^m$, and the minimum below is interpreted as one. Up to a constant independent of $x$, the weighted Gaussian density is the square of this quotient times $g(x)=exp(m-x^2/2)(x/a)^(2m)$. On each half-line the logarithm of $g$ has maximum zero at $abs(x)=a$ and second derivative $-1-2m/x^2$. Hence $g(x)<=exp(-(abs(x)-a)^2/2)$ and $g$ is bounded below by an absolute positive constant for $abs(x-a)<=1/sqrt(m)$, where the second derivative is bounded in modulus.

For $abs(z)<=1$, $abs(T_N(z))=abs(sin(N arcsin z))$; thus the quotient has modulus at most $min(1,1/(N abs(z)))$ and at least $2/pi$ when $abs(x-a)<=1/sqrt(m)$, since then $N abs(arcsin z)<=pi/2$. Its squared integral in $x$ over $abs(z)<=1$ is $O(sqrt(m)/N)$. For $abs(z)>1$, $abs(T_N(z))<=(2 abs(z))^N$ and $abs(abs(x)-a)>=(20-2 sqrt(2)) sqrt(m) abs(z)$. The product of $g$ and the squared quotient is therefore at most $exp(-100m z^2)$ there. The total integral is $O(1/sqrt(m))$ and the central interval contributes at least a constant times $1/sqrt(m)$, as claimed.

Now take $k=3m$, $S_n=n^(-1/2) sum_(i=1)^n X_i$, weight $W(S_n)$, $F=(S_n-a)^d$ and $h=m^(-d/2)$. For each fixed $m$, the weighted probability tends to the Gaussian one by the central limit theorem on the bounded interval (whose endpoints have zero Gaussian mass) and moment convergence for the denominator. All fixed moments converge by expanding the sign sums and counting pairings. Also $b_j^2<=d R_j^2/n$ by symmetry. For $n>=2d$,
$ c_d a^(d-j) <= R_j <= C_d a^(d-j). $
Indeed terms of degree below $j$ in the ordinary power expansion contribute nothing to this tail, and all powers of $S_n$ up to $d$ have bounded RMS depending only on $d$. For the lower bound each degree-$j$ Walsh coefficient has magnitude at least $binom(d,j) a^(d-j) j! n^(-j/2)$ from the $j$th power alone: higher contributing powers have the same parity and hence the same sign. Sum their squares over the $binom(n,j)$ sets. Consequently $(h/R_j)^(1/d)$ has order $m^(-1+j/(2d))$. Taking $n$ arbitrarily large first removes the influence term while the weighted probability stays bounded below. This forces the second exponent in @upper, without any claim of optimal constants in $d$.

#heading(numbering: none)[Formal verification: partial]

`StablePack.disjoint_packing` proves the finite selection of disjoint restrictions from the mass and load bounds. `StablePack.grouped_packing` groups them with the lower bound $64h^2$ on internal mass and controls how many groups a monomial misses. In `RadiusCascade.lean`, `layers` sums the recurrence @step. `upper_witness` deduces the two exponents in @upper, including at radius zero, from the recurrence for positive radii and the stated scalar conditions on the layers, loads and masses. The dimension-free constant is bounded in `C_bound`. These proofs do not yet derive the recurrence for Hilbert polynomials. The Fourier and noise estimates, stability and cancellation argument, passage to the polynomial weights and sharpness constructions remain paper proofs.
