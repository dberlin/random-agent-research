#set document(title: "An unweighted projection bound for sign matrices", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show math.equation.where(block: true): set math.equation(numbering: "(1)")
#show heading.where(level: 1): set text(size: 14pt)

#align(center)[#text(size: 18pt, weight: "bold", hyphenate: false)[An unweighted projection bound for sign matrices]

Daniel Berlin \ 27 December 2026]

*Abstract.* Let $S$ be an $m$ by $n$ sign matrix. Put $D=frac(m n,gamma_2^*(S))$, where $gamma_2^*$ is the dual of the factorization norm. Project the columns of any real matrix with signed margins at least one off any $d$-dimensional subspace. Its trace norm, divided by $sqrt(m n)$, remains at least $D-frac(9d,4)$. We give a positive bound throughout $d<D$, with no weights on the trace norm. This answers the dual-norm question in Werby's robust Forster theorem. The point is to keep track of how much of the projection diagonal has already been spent on the rows that were rescaled.#footnote[The projection argument of Lemma 2 is formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/mixed-margin")[github.com/dberlin/random-agent-research/tree/main/mixed-margin].]

= Results

Write $norm(X)_*$ for the sum of the singular values, $norm(X)$ for the largest singular value and $norm(X)_F$ for the Frobenius norm. The symbol $S ∘ X$ denotes entrywise multiplication; inequalities between matrices are entrywise unless otherwise stated. The factorization norm $gamma_2(X)$ is the minimum of $max_i norm(l_i)_2 max_j norm(r_j)_2$ over representations $X_(i j)=⟨l_i,r_j⟩$ by real vectors. Its dual is $gamma_2^*(M)=max_(gamma_2(X)<=1) ⟨M,X⟩$, with the ordinary sum pairing of matrices. We take $m,n>0$, $0<=d<=m$ and real spaces. Define
$ D=frac(m n,gamma_2^*(S)), quad D_0=frac(sqrt(m n),norm(S)). $ <scale>
One has $D>=D_0$. Indeed $norm(X)_*<=sqrt(m n) gamma_2(X)$ by the Frobenius product bound on the trace norm of a factorization, and trace duality gives the assertion.

For $0<=x<=1$ put
$ s(x)=sqrt(1+3x)-1, quad H(x)=(1-s(x))^2 (1+s(x)/2). $ <curve>
Extend $H$ by zero for $x>1$. It is nonincreasing: $s$ increases and the derivative of $(1-s)^2(1+s/2)$ in $s$ is $-3(1-s^2)/2$. In the following, $P$ denotes orthogonal projection onto $U^⊥$, for an arbitrary subspace $U$ of $RR^m$ of dimension $d$.

*Theorem 1.* If $S ∘ X>=1$, then
$ frac(norm(P X)_*,sqrt(m n)) >= D H(d/D) >= D-frac(9d,4). $ <main>
In fact @main holds with the larger threshold
$ D_+=frac(m n,min_(S ∘ M>=1) gamma_2^*(M)). $ <optimal>
The minimum exists because the norm dominates each absolute entry. The spectral scale gives a different estimate:
$ frac(norm(P X)_*,sqrt(m n)) >= D_0 (1-d/D_0)_+^2. $ <spectral>
Take the largest applicable bound. In particular if $S ∘ (A+B)>=1$ and $"rank"(A)<=d$, then
$ gamma_2(B)>=frac(norm(B)_*,sqrt(m n))>=D_+ H(d/D_+). $ <mixed>
To see this, project off the column space of $A$ and use trace-norm contraction and monotonicity of $H$. The spectral version applies in the same way. Neither conclusion assumes bounded entries in the summand of low rank.

At $d=0$ and at $B=0$ (scale strict signs to unit margin) this recovers the classical margin and sign-rank bounds with the dual norm. For background see #link("https://doi.org/10.1007/s00493-007-2160-5")[Linial, Mendelson, Schechtman and Shraibman, _Complexity measures of sign matrices_]. The #link("https://www2.mta.ac.il/~adish/Pubs/Papers/complexity_matrices.pdf#page=14")[sign-pattern variant] after their Lemma 4.4 on page 452 already gives the sign-rank endpoint at @optimal. The new assertion concerns the interpolation, including its intermediate *unweighted* trace bound. #link("https://hexagonmath.org/pdf/2612.07654v1#page=3")[Werby, Theorems 1.2 and 1.4] obtains $D_0 F((d/D_0)^2)$, where
$ F(x^2)=sup_(0<a<1) (1-a)(1-x/sqrt(a))_+. $ <werby>
Page 3 asks about replacing the spectral scale in Theorem 1.2 by $D$. We show below that $H(x)>F(x^2)$ for $0<x<1$. Repeating rows and columns to optimize a weighted spectral bound would change the trace being estimated; our main proof makes no such change.

= A budget for the projection diagonal

*Lemma 2.* For any positive numbers $epsilon_i$ there is a diagonal matrix $0<=W<=I$ with entries in $[0,1]$ such that, writing $E={i:W_(i i)<1}$ and $Q$ for orthogonal projection onto $W U$,
$ Q_(i i)<=epsilon_i quad ("all" i), quad sum_(i in E) epsilon_i+sum_(i ∉ E) Q_(i i)<=d. $ <spent>
The individual caps and the first sum are #link("https://arxiv.org/html/1408.5099v1#S5")[Cohen, Lee, C. Musco, C. Musco, Peng and Sidford, _Uniform Sampling for Matrix Approximation_, Theorem 2]. The second sum is also available from their proof: keep the untouched leverages in the rank sum at every sufficiently late iterate and apply their Lemma 6. Here is a direct compactness proof. It does not require differentiating a determinant or assuming continuity of projections at a loss of rank.

*Proof.* For a vector of weights $w in [0,1]^m$ let $W=op("diag")(w)$ and denote the leverages of $W U$ by $p_i(w)$. Equivalently, $p_i(w)$ is the least nonnegative number $p$ such that $(w_i x_i)^2<=p norm(W x)_2^2$ for all $x in U$. Indeed, Cauchy–Schwarz with the projection of the $i$th basis vector gives the inequality, and this projected vector itself gives equality if it is nonzero. Also $sum_i p_i(w)=dim(W U)<=d$.

Minimize $sum_i w_i$ over weights as above and payments $l_i>=0$ with
$ sum_i l_i<=d, quad w_i=1 " or " l_i>=epsilon_i, quad (w_i x_i)^2<=l_i norm(W x)_2^2 quad (x in U). $ <pay>
The constraints are closed in weights and payments. The feasible set is bounded, and nonempty by taking unit weights and actual leverages. Fix a minimizer and write $p_i=p_i(w)$, so $l_i>=p_i$.

Suppose $p_i>epsilon_i$. Then $w_i>0$. Reduce only that weight by the factor $t=(1+epsilon_i/p_i)/2<1$. The new leverages satisfy
$ p'_j>=p_j quad (j!=i), quad p'_i>=t^2 p_i>=epsilon_i. $
Indeed the squared norm in @pay can only decrease, while the squared numerator is unchanged or multiplied by $t^2$. The last inequality is arithmetic–geometric mean. The sum of leverages cannot increase because the new space is a linear image of the old one. Hence $l'_j=l_j+p'_j-p_j$ is feasible: every payment still dominates its leverage, payments at other rows have not decreased, and the changed coordinate receives at least its cap. This contradicts minimality. Thus every leverage is capped, and @spent follows by charging the changed caps and the remaining actual leverages to the same payments.

= The two scalar budgets

Write $bb(E)$ for the uniform mean on the whole index set in question, so that a mean with an indicator always includes the probability of its event.

*Lemma 3.* Suppose $0<=x<1$, $u>0$, $bb(E) u^(-2)=1$. On a discarded set $E$ spend $c=bb(E)[1_E u^2]<=x$. On its complement $G$ take any nonnegative $z$ with $bb(E)[1_G z^2]<=x-c$. Set $h=bb(E)[1_G u]$, $k=bb(E)[1_G z]$. Then
$ h^2-k^2>=H(x). $ <side>
If $u=1$ identically, the right side may be increased to $(1-x)^2$.

*Proof.* Write $b$ for the discarded fraction. By Cauchy, $b^2<=c bb(E)[1_E u^(-2)]$, so $b<1$. When $c>0$ this also gives $b^2<c$. By convexity of the inverse square on the retained set and Cauchy for $z$,
$ h^2>=frac((1-b)^3,1-b^2/c)>=(1-b)(1-c), quad k^2<=(1-b)(x-c). $ <budget>
The middle inequality is $(b-c)^2>=0$. At $c=0$ take $b=0$ and interpret the first lower bound as one. Thus
$ h^2-k^2>=h^2 frac(1-x,1-c). $
In the uniform case $b=c$ and $h=1-c$, which proves the improvement.

For fixed $0<c<1$, the derivative in $b$ of the first lower bound in @budget has the sign of $b^2+2b-3c$. The minimum is attained at $s(c)$ and equals $H(c)$. Finally
$ frac(H(c),(1-c)^2)=frac(9(1+s(c)/2),(3+s(c))^2) $ <ratio>
is decreasing, by differentiation in $s(c)$. Hence $h^2-k^2>=H(c)(1-x)/(1-c)>=H(x)$, as claimed.

= The certificate

Take any $M$ with $S ∘ M>=1$. In this section write $g=gamma_2^*(M)$ and $D=frac(m n,g)$, so $M=S$ gives @scale and a minimizer gives @optimal. There are strictly positive probability vectors $p,q$ such that, for $Y_(i j)=frac(M_(i j),sqrt(p_i q_j))$, we have $norm(Y)<=g$. Indeed $g$ is the maximum Gram pairing with the symmetric matrix having zero diagonal blocks and off-diagonal blocks $M/2,M^T/2$, subject to a positive semidefinite Gram matrix with diagonal one. Shorter vectors can be padded in private orthogonal coordinates. The dual minimizes $sum_i a_i+sum_j b_j$ subject to
$ mat(op("diag")(a),-M/2; -M^T/2,op("diag")(b)) ⪰ 0. $
Both programs are strictly feasible, by the identity and by large constant diagonals. The dual optimum is attained with value $g$ by semidefinite duality. The diagonal entries are positive by the two by two principal minors. Reciprocal rescaling of the two blocks preserves feasibility and forces equal sums $g/2$ at an optimum. Conjugating by the inverse square roots of the diagonals now gives the assertion with $p=2a/g$, $q=2b/g$.

Write $u_i=1/sqrt(m p_i)$, $v_j=1/sqrt(n q_j)$. Thus $bb(E)_i u_i^(-2)=bb(E)_j v_j^(-2)=1$ and
$ Y_(i j)=sqrt(m n) u_i v_j M_(i j), quad norm(Y)<=g=frac(m n,D). $
For @spectral use exactly the same normalization with $M=S$, $u=v=1$, $g=sqrt(m n) norm(S)$ and $D=D_0$ throughout this section. Suppose $x=d/D<1$; otherwise the assertion is trivial.

Apply Lemma 2 with $epsilon_i=D u_i^2/m$, retaining its $E,W,Q$. Put
$ z_i=sqrt(frac(m Q_(i i),D)), quad T_j=frac(sqrt(D/m),sqrt(m n)) norm(Q Y_(dot,j))_2. $ <charges>
Then $z_i<=u_i$ on all rows and
$ bb(E)_i [1_E u_i^2]+bb(E)_i [1_(E^c) z_i^2]<=x, quad bb(E)_j T_j^2<=x. $
The first bound is @spent; the second uses $norm(Q Y)_F^2<=d g^2$. Discard columns $J={j:T_j>v_j}$ and let $B$ be the diagonal selector of the others. In particular
$ bb(E)_j[1_J v_j^2]+bb(E)_j[1_(J^c) T_j^2]<=x. $
This is where the two sides acquire the same budget. Write $(h,k)$ for the retained means from Lemma 3 on rows with $(u,z)$ and $(h',k')$ for those on columns with $(v,T)$.

Take $Z=W(I-Q)Y B$. Its columns are orthogonal to $U$, because $(I-Q) W U=0$, and $norm(Z)<=g$. Moreover
$ abs((Q Y)_(i j))<=sqrt(Q_(i i)) norm(Q Y_(dot,j))_2=sqrt(m n) z_i T_j. $
On retained columns $z_i T_j<=u_i v_j<=S_(i j) Y_(i j)/sqrt(m n)$, so $S ∘ Z>=0$ everywhere, even on rescaled rows. On the rectangle of unchanged rows and retained columns the signed entries divided by $sqrt(m n)$ are at least $u_i v_j-z_i T_j$. Consequently
$ frac(⟨S,Z⟩,(m n)^(3/2))>=h h'-k k'>=sqrt((h^2-k^2)(h'^2-k'^2))>=H(x). $ <lower>
The second inequality follows by squaring: the difference of squares is $(h k'-h' k)^2$ and each retained first mean dominates its second. In the spectral case the last bound is $(1-x)^2$.

Since $S ∘ X>=1$ and $Z=P Z$, we have $g norm(P X)_*>=⟨P X,Z⟩=⟨X,Z⟩>=⟨S,Z⟩$. Together with @lower this proves the two projected estimates.

= Comparison and bounded errors

*Constants.* Equation @ratio implies
$ H(x)>=(1-x)^2(1-x/4)>=1-9x/4 $ <linear>
for $0<=x<=1$. In fact $x=s(s+2)/3$ with $s=s(x)$, and the first inequality reduces to $(s+3)^2(s+2)>=12(s+3/2)$. This also proves the linear consequence for all $x$, since its right side becomes negative. The coefficient $9/4$ is the slope loss of this estimate at zero, not a claim of optimality.

For $0<x<1$ let $y=sqrt(a)$ at the maximum in @werby. There is an interior maximum since the expression is positive somewhere and vanishes at both ends. Differentiating gives $x=2 y^3/(1+y^2)<=y^2$. Therefore
$ frac(F(x^2),(1-x)^2)=frac((1+y)^2(1+y^2),(1+y+2y^2)^2)<=1-y^2/2<=1-x/2. $
After multiplying the middle inequality by twice the denominator, the difference is $y^2(1-y)(4y^3+8y^2+7y+5)$. This and @linear give strict improvement everywhere in the open interval. At zero the factors are one and at one both vanish.

*Error fraction.* In the spectral case write $x=d/D_0<=1$. There is a matrix $Z_0$ with columns orthogonal to $U$ such that
$ norm(Z_0)<=norm(S), quad 0<=S ∘ Z_0<=2, quad frac(1,m n) sum_(i,j) abs(S_(i j)-(Z_0)_(i j))<=2x-x^2. $ <error>
For $x=1$ take zero. Otherwise use $Z_0=Z/sqrt(m n)$ from the spectral proof. Its signed entries lie between zero and two, so the absolute difference costs at most one outside the retained rectangle. On that rectangle it is bounded by $z_i T_j$. The total mean difference is thus at most $1-h h'+k k'<=1-(1-x)^2$. Unlike the proof of @main, this uses uniform weights.

Suppose $A$ has rank at most $d$, $S ∘ A>=1$ outside a set of cells $L$, and $S ∘ A>=-eta$ on $L$, for $eta>=0$. Take $U$ to contain the columns of $A$. Orthogonality gives
$ 0>=sum_(i,j) S_(i j)(Z_0)_(i j) (1/(1+eta)-1_((i,j) in L)). $
The factor in parentheses has absolute value at most $max(1,eta)/(1+eta)$. Replacing the signed certificate by one using @error yields
$ frac(abs(L),m n)>=frac(1-max(1,eta)(2x-x^2),1+eta). $
For $eta=1$ this gives $(1-x)^2/2$, approaching one half when $1<=d=o(D_0)$. Choosing the better constant sign attains this limiting fraction with rank one. The bound does not cover unbounded negative errors.

*Example.* If $S$ is a Hadamard matrix of order $n$, the spectral scale is $sqrt(n)$, and so is the dual scale: use $S/sqrt(n)$ in the dual pairing, factoring it by the coordinate vectors and its unit columns. At $d<=sqrt(n)$ the spectral conclusion gives the lower bound $sqrt(n)(1-d/sqrt(n))^2$ on the normalized projected trace. In particular $o(sqrt(n))$ free coordinates leave the leading term unchanged.

= Transfer between two masks

Here is a second application of reweighting. It compares two sets of entries even if negative scores are arbitrarily large. Unlike the trace theorem it needs no sign or magnitude control outside the first set.

*Theorem 4.* Let $H,G$ be zero-one masks of size $m$ by $n$, and $J$ the all-ones matrix. Suppose $h,g>0$ and
$ norm(H-h J)<=sigma_H, quad norm(G-g J)<=sigma_G. $
For $alpha=h/g$ and $0<delta<=alpha$ put
$ K=frac(1,g) (sigma_G+frac(sigma_H+alpha sigma_G,delta)). $
For every $d$-dimensional subspace $U$ of $RR^m$ there is a diagonal $0<=W<=I$ changing at most a fraction $d K/sqrt(m n)$ of rows. Except for at most the same fraction of columns, there are weights $w_(i j) in [alpha-delta,alpha+delta]$ such that, simultaneously for every $f in U$,
$ sum_i H_(i j) W_(i i) f_i=sum_i G_(i j) W_(i i) w_(i j) f_i. $ <restore>
Thus for every matrix $A$ with columns in $U$ and $A_(i j)<=1$ wherever $H_(i j)=1$,
$ bb(E)[H A]<= frac(2d K,sqrt(m n))+(alpha+delta) bb(E)[G A_+]. $ <mask>
Here products inside cell averages are entrywise. For $h=g=1/4$, $delta=1/2$ and both norm bounds $lambda sqrt(m n)$ the additive term is $40d lambda$ and the multiplier is $3/2$.

*Proof.* If $K=0$ take $W=I$ and $w=alpha$. Otherwise put $tau=sqrt(n/m)/K$. Apply Lemma 2 with constant caps $tau$, changing at most $d/tau$ rows. Write $P$ for a matrix with orthonormal columns spanning $W U$ and rows $p_i^T$, so $norm(p_i)_2^2<=tau$. If this space is zero there is nothing to restore. For column $j$ set
$ C_j=P^T op("diag")(G_(dot,j))P, quad a_j=P^T (H-alpha G)_(dot,j). $
We have
$ sum_j norm(C_j-g I)_F^2<= sigma_G^2 sum_i norm(p_i)_2^4<=sigma_G^2 tau d, quad sum_j norm(a_j)_2^2<=(sigma_H+alpha sigma_G)^2 d. $
Indeed, apply the transpose of the centered second mask to each vector with entries $P_(i r)P_(i s)$ and sum the squares over $r,s$. For the other bound use $h-alpha g=0$ and apply the transpose of the mask difference to each column of $P$.

Exclude a column if $norm(C_j-g I)_F+frac(sqrt(tau) norm(a_j)_2,delta)>=g$. By the triangle inequality in Euclidean space over the columns, the sum of squares of the left sides is at most $tau d (g K)^2$, so at most $tau d K^2$ columns are excluded. On all others $C_j$ is invertible with smallest eigenvalue at least $g-norm(C_j-g I)_F>0$. Set
$ w_(dot,j)=alpha bold(1)+P C_j^(-1)a_j. $
The correction is bounded coordinatewise by $frac(sqrt(tau) norm(a_j)_2,g-norm(C_j-g I)_F)<delta$. Multiplication by $P^T op("diag")(G_(dot,j))$ gives $P^T H_(dot,j)$, proving @restore because $W f$ lies in the column space of $P$.

Both exceptional fractions are at most $d K/sqrt(m n)$. On an omitted column, charge $H_(i j) A_(i j)<=1$ at every cell. On any other column replacing $A$ by $W A$ on the left costs at most one per changed row, even on negative entries. Now use @restore and the nonnegative bounded weights to get @mask. No estimate of the negative tail was used.

#pagebreak(weak: true)
= Provenance

Werby's #link("https://hexagonmath.org/2612.07654v1")[robust Forster theorem] is the starting point, including the projection strategy and the question on page 3. The compact payment argument above replaces the #link("https://hexagonmath.org/pdf/2612.07654v1#page=5")[regularized determinant] approach. The focused LeakageProofs investigation (Z2088–90) applied unequal caps to one-sided moment transfer and obtained the starting linear-loss estimates. The present argument developed from the coordinator's normalized dual witness and TraceEnvelope's observation that the unchanged rows inherit only the unspent leverage. Applying the budget to both sides gives the square in @curve. TraceGeometry independently obtained the same curve, pointed out the earlier reweighting result and suggested the sign-pattern extension and the sharper bounded-error multiplier. These are internal research credits, not external certification.

== Formal scope

The Lean 4.36 proof of Lemma 2 is `MixedMargin.Flat.flatten`. It combines the compact payment argument with the Euclidean projection characterization and trace identity. Theorem 4 is proved end to end: `MixedMargin.Mask.restore` gives @restore with the exceptional fractions, `mean_le` gives @mask, and `quarter_mean_le` gives the constants $40$ and $3/2$. Centered operator bounds are expressed as squared Euclidean inequalities for every test vector. The proof constructs the scaled basis, solves the Gram equations on retained columns and handles $K=0$ separately.

For Theorem 1, `MixedMargin.Bound.dual` constructs a contraction with the required pairing simultaneously against every unit-margin matrix and every subtraction with columns in the given subspace, assuming the normalized weights and their operator estimate. The finite budgets, scalar optimization, comparison with @werby, projection and annihilation are formalized. Semidefinite normalization, identification with the trace norm, the uniform spectral specialization and the bounded-error application remain paper proofs.
