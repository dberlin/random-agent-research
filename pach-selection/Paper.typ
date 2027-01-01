#set document(title: "Sharp Bounds for Pach’s Selection Theorem and Extremal Solid Angles of Simplices", author: "Daniel Berlin")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let EE = $bb(E)$
#let tr = math.op("tr")
#let conv = math.op("conv")
#align(center)[#text(size: 16pt, weight: "bold")[Sharp Bounds for Pach’s Selection Theorem \
and Extremal Solid Angles of Simplices]

Daniel Berlin]

*Abstract.* Given $k+1$ finite point sets in $RR^k$, what fraction of each can we always retain so that all rainbow simplices have a point in common? We prove that the optimal fraction is $c_k=(e/(2 pi k))^(k/2) exp(o(k))$ and that $c_2=1/6$. Both results hold for arbitrary Borel probability measures. We prove that the regular simplex uniquely maximizes both the smallest solid angle and the geometric mean of its vertex solid angles. The product bound persists when all vertex cones are moved to a common apex anywhere in the unit ball, giving $c_k<=rho_k$, the regular vertex angle. We also prove that a spherical simplex of prescribed polar volume has greatest volume when regular. For angles along faces, we prove the minimum-angle comparison in codimension three, in codimension four for $k>=25$, for nonobtuse dihedrals up to a positive linear fraction of the dimension, and in every codimension for orthocentric simplices. The sharp asymptotic, the exact planar constant and these face comparisons are formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/pach-selection")[github.com/dberlin/random-agent-research/tree/main/pach-selection].]

= The selection constant

Put $d=k+1$, where $k>=1$. A transversal of $X_1,dots,X_d subset.eq RR^k$ chooses one point $x_i$ from each $X_i$. Its rainbow simplex is the *closed* convex hull $conv\{x_1,dots,x_d\}$, possibly degenerate. Let $c_k$ be the supremum of the $c$ such that for every $n>=1$ and every choice of $n$-point sets $X_i$, there are $Y_i subset.eq X_i$ with $abs(Y_i)>=c n$ and a single point $p$ in the simplex of every transversal of the $Y_i$. The sets need not be disjoint.

Write $kappa_k=pi^(k/2)/Gamma(1+k/2)$ for the volume of the Euclidean unit ball in $RR^k$. Write $rho_k$ for the normalized solid angle at a vertex of a regular $k$-simplex.

#block(breakable: false)[
*Theorem 1.* As $k$ tends to infinity,
$ lim_(k -> infinity) sqrt(k)c_k^(1/k) = sqrt(e/(2pi)). $
Equivalently $c_k=(e/(2 pi k))^(k/2) exp(o(k))$.
For every $k>=1$ we also have the explicit bounds
$ alpha_* := frac(e^(-1/96) d!, 2 d^(d+1) kappa_k (2d)^k), quad alpha_0:=max(alpha_*, alpha_+) <= c_k <= rho_k, $
where $alpha_+$ is given explicitly in Theorem 2′.
For nonempty finite sets of arbitrary sizes one can retain at least $alpha_0 abs(X_i)$ points of each color. If every original transversal is affinely independent, the common point can be taken in the interior of every retained simplex. For arbitrary Borel probability measures $mu_1,dots,mu_d$ on $RR^k$ there are closed sets $Y_i$ with $mu_i(Y_i)>=alpha_0$ and a point in every closed rainbow simplex of the $Y_i$. In all these lower bounds one may also use $exp(-O(d^(1-nu)))/(k! kappa_d)$ uniformly as $k$ grows, with $nu=10^(-9)/16$.
]

Stirling gives $kappa_k^(1/k) tilde.eq sqrt(2 pi e/k)$ and $(k!)^(1/k) tilde.eq k/e$ with ratios tending to one. Thus $sqrt(k) alpha_*^(1/k) -> 1/(2e sqrt(2pi e))$. Theorem 2′ improves this limit by a factor $2e^(3/2)$: $sqrt(k) alpha_+^(1/k) -> 1/sqrt(2pi)$ since $(d!/d^d)^(1/k)->1/e$. Theorem 2″ further gives $c_k>=(2 pi k)^(-k/2) k^(-O(1))$. Theorem 7 gives $sqrt(k) rho_k^(1/k)->sqrt(e/(2pi))$, and Theorem 10 gives the exact upper comparison. The sharp form of Theorem 2 below removes the remaining factor $sqrt(e)$ in the exponential base: $sqrt(k)(k! kappa_d)^(-1/k)->sqrt(e/(2pi))$.

*Context.* Pach \[P\] proved positive-fraction selection with interior containment for disjoint sets in general position. Fox, Pach and Suk \[FPS, Theorem 1.6\] obtained the lower bound $2^(-O(k^2 log(k+1)))$ for closed simplices with disjoint equal-sized classes in joint general position. Karasev, Kynčl, Paták, Patáková and Tancer \[KKPPT, Theorems 2 and 5\] gave the upper bound $exp(-(1/2-o(1)) k ln k)$ and a version of selection for Borel probability measures. A separate #link("https://github.com/1337isnot1337/solved-conjectures/tree/main/results/pach-selection-constant")[argument by Claude and Cinna Davis] gives a lower bound of order $exp(-O(k ln k))$. We also use isotropic normalization and a determinant-square estimate. Here we determine the next term as well: $ln c_k=-(k/2) ln k+(k/2)ln(e/(2pi))+o(k)$.

*Extremal angles.* Karasev et al. \[KKPPT, Question 7\] ask whether the regular simplex maximizes the minimum vertex angle. Akopyan and Karasev \[AK, Conjectures 2.1 and 2.2\] relate this to spherical volume under a polar volume constraint. They prove the minimum-angle statement in dimension three and a local result in dimension four. Theorems 8 and 9 below answer both questions in every dimension. Theorem 10 handles a further issue in selection: the common point need not be the center of the ball. Theorem 1′ below gives equality for $k=2$; the comparison does not imply equality in general.

Cao, Qi and Wang \[CQW, Theorem 4.1\] allow arbitrary $[0,1]$-valued tuple weights under joint general position, even within colors and do not optimize dimension dependence. At full density their product bound also implies a positive fraction in each class. Here we work with product laws and require independence only for transversals in the open-cone argument. Their §4.1 also uses a common vector that survives independent replacements of basis vectors. Our task is to control the fraction sharply as dimension grows. Higher powers of the determinant and a comparison for thin convex hulls give the sharp asymptotic.

= The exact planar constant
For one law, #link("https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf")[Ceder, Theorem 3] gives a partition into six equal sectors. #link("https://www.combinatorics.org/ojs/index.php/eljc/article/download/v13i1n10/pdf")[Bukh, Proposition 1 and Figure 1b] uses alternating sectors to obtain triangles containing the center. We need a cover for two prescribed laws that works for every third law.

*Theorem 1′.* In the plane $c_2=1/6$. In fact, given just two Borel probability measures $mu_1,mu_2$, we can fix a point $p$ and at most six triples $(A_j,B_j,C_j)$ of closed sectors at $p$ such that
$ mu_1(A_j) >= 1/6, quad mu_2(B_j) >= 1/6, quad union.big_j C_j = RR^2. $
For each triple the opening angles sum to $pi$ and every triangle with vertices in its three sectors contains $p$. Sectors include the vertex and may be rays or half-planes.

Indeed, once we have the triples, any third probability measure assigns mass at least $1/6$ to some $C_j$. For finite nonempty sets this retains at least $ceil(abs(X_i)/6)$ points of each color. Conversely Theorem 10 gives $c_2 <= rho_2 = (pi/3)/(2 pi)$. The point and the list of choices in the lower bound are independent of the third color.

== Opposite thirds

First suppose both measures are absolutely continuous and positive on every open disk. Choose axes so some horizontal line bisects both. For a unit normal each projected median is unique and continuous in the normal: bracket it between two levels giving strict inequalities and use nullity of the boundary lines. The difference of the medians changes sign when the normal is reversed.

Write $U_i(h),D_i(h)$ for the masses above and below height $h$. The heights at which all four exceed $1/3$ form a bounded open interval $(l,r)$ containing the common median. At $l$ at least one lower mass equals $1/3$; at $r$ at least one upper mass does. For $p=(t,h)$ and $h in (l,r)$ set $s=(x-t)/(y-h)$. Define slopes $a_i,b_i,c_i,d_i$ by
$ mu_i\{y>h,s<=a_i\}=mu_i\{y>h,s>=b_i\}=mu_i\{y<h,s<=c_i\}=mu_i\{y<h,s>=d_i\}=1/3. $
These are unconditional masses. All slopes are continuous in $(t,h)$ by the same bracketing argument. For fixed $h$ the upper slopes decrease strictly from $+infinity$ to $-infinity$ as $t$ increases, and the lower slopes increase strictly from $-infinity$ to $+infinity$. To see this, test each fixed slope $q$: the event $s<=q$ means $x<=t+q(y-h)$ above and $x>=t+q(y-h)$ below. Moving the intercept sweeps an open strip of positive mass, and the limiting masses follow by monotone convergence.

There are therefore unique continuous crossing abscissae $T(h),V(h)$, defined respectively by
$ a_1=c_2 quad "and" quad b_2=d_1. $
Here the subscripts on slopes denote colors. As $h$ decreases to $l$, if $D_2(l)=1/3$ then $c_2$ tends to $+infinity$ at every fixed $t$, forcing $T$ to tend to $-infinity$. If $D_1(l)=1/3$ then $d_1$ tends to $-infinity$, forcing $V$ to tend to $+infinity$. Indeed at the endpoint every finite slope cuts off strictly less than the full mass on that side. Any crossing not forced to diverge extends continuously to a finite crossing there, since both relevant side masses still exceed $1/3$. Thus $T<V$ near $l$. At $r$ the alternatives are $T -> +infinity$ if $U_1(r)=1/3$ and $V -> -infinity$ if $U_2(r)=1/3$, so $T>V$ near $r$. Take a height with $T=V$ and use this common abscissa.

Measure angles by the direction $(-cos u,sin u)$. On each half-turn the slope $-cot u$ increases from $-infinity$ to $+infinity$. Let $theta_0=0$, choose $theta_1 in (0,pi)$ at slope $a_1=c_2$ and $theta_2 in (pi,2pi)$ at slope $b_2=d_1$, and set $theta_3=2pi$. The first and last intervals have mass $1/3$ for the first law, and their translates by $pi$ have mass $1/3$ for the second. Subtraction gives the middle third for both. This argument does not require the middle interval to have width at most $pi$.

== A covering walk

Write $[u,v]$ for the closed sector swept from angle $u$ to angle $v$. Split each interval $[theta_i,theta_(i+1)]$ into equal first-law masses at $alpha_i$, and independently split its opposite into equal second-law masses at $beta_i+pi$. Extend all three sequences by the rule $theta_(i+3)=theta_i+2pi$, and likewise for $alpha,beta$. For each $i$ modulo three take the following two rows, discarding a row if the last interval ends before it starts on the real line:
#table(columns: (auto,1fr,1fr,1fr), align: center, stroke: none,
  [], [$A$], [$B$], [$C$],
  [I], [$[alpha_(i-1),theta_i]$], [$[theta_i+pi,beta_i+pi]$], [$[beta_i,alpha_(i-1)+pi]$],
  [II], [$[theta_i,alpha_i]$], [$[beta_(i-1)+pi,theta_i+pi]$], [$[alpha_i+pi,beta_(i-1)+2pi]$])
Every retained row has the required first two masses. For $a<=d<=b<=a+pi$, consider the sectors $[a,d], [d+pi,b+pi], [b,a+pi]$. Unless a vertex is $p$, the negative middle displacement points between the outer two in a half-turn. If the outer vectors are opposite their segment contains $p$; otherwise the negative middle vector is a nonnegative combination of them. This proves containment and the widths sum to $pi$. Row I has $a=alpha_(i-1),d=theta_i,b=beta_i$; row II starts at $beta_(i-1)+pi$ and interchanges the first two colors.

To see coverage, lift the six last intervals to successive steps, allowing backward steps:
$ beta_i &-> alpha_(i-1)+pi -> beta_(i-2)+2pi -> alpha_(i-3)+3pi \
 &-> beta_(i-4)+4pi -> alpha_(i-5)+5pi -> beta_(i-6)+6pi = beta_i+2pi. $
These are alternately rows I and II with the index decreasing by one, up to full turns. For every level strictly above the start and at most the end, the first visit to or above it uses a forward step crossing it. Thus the retained steps cover a full turn, including the initial direction by periodicity. No ordering of the two splits within a third is needed.

== Passing to arbitrary laws

Apply the construction to $X_i+G_i/n$, where $X_i$ has law $mu_i$ and $G_i$ is an independent standard planar Gaussian. There is a fixed closed ball about zero with exterior probability less than $1/6$ for both smoothed laws uniformly in $n$, by the bound $norm(X_i)+norm(G_i)$. Some third sector contains zero; its first two sectors meet this ball. Thus the corresponding triangle puts the common vertex in the ball.

Pass to a subsequence with fixed retained labels, convergent vertices, and convergent starting directions and widths in $[0,pi]$ for each of the finitely many sectors. A convergent sequence of points in moving sectors lands in the limiting sector: write the displacement as a radius times the direction at a fraction of the opening and extract a convergent subsequence of fractions. Conversely every point in the limiting sector is approximated along the entire subsequence by fixing that radius and fraction. Each point of the plane occurs in one third sector infinitely often, so the limiting third sectors cover. Approximating each transversal and passing to a subsequence of its barycentric coefficients proves containment in the limit. Finally the upper limit of the indicators of $X_1+G_1/n in A_j^(n)$ is at most the indicator of $X_1 in A_j$. Reverse Fatou gives $mu_1(A_j)>=1/6$, and likewise for $B_j$. No boundary-null assumption on the original laws is needed.


= A common ray and a normalization

Work with row vectors. For a basis with rows $x_1,dots,x_d$ its open cone consists of all $sum_i b_i x_i$ with every $b_i>0$. We use a finite list of vectors of each color, assigning positive weights summing to one within each list. We always select indices, even if two vectors agree.

*Proposition 2.* Suppose every transversal of the $d$ lists in $RR^d$ is a basis. One can retain indices of weight at least $alpha_*$ in each list so that the open cones of all retained transversals contain the same nonzero vector.

The conclusion is invariant under a common invertible linear map and individual positive rescalings. It is also open for fixed retained indices: if $r$ is a common vector and $M$ is any retained transversal matrix, then $r M^(-1)$ is entrywise positive. Invertibility and these strict inequalities persist with the same $r$ under sufficiently small perturbations, since there are only finitely many such matrices.

*Normalization.* For each invertible matrix $T$ replace every input row $v$ by $v T / norm(v T)$. Take the closure of the resulting configurations in the finite product of unit spheres. We will work at a point of this compact closure, not necessarily at a configuration realized by an invertible $T$. This is a weighted radial isotropic normalization; see \[AAKS\] for the general theory. We give the argument for the closure here.

Choose an index independently from each list according to its weights. In any configuration let $x_i$ be the chosen row of color $i$ and $D$ the matrix of the rows in color order. For a transversal of indices $J$ write $p_J$ for its probability and $D_J$ for its matrix. Maximize the continuous function
$ G=product_J abs(det D_J)^(2 p_J) $
on the closure. Its value at $T=I$ is positive, so all transversal matrices at a maximizer are invertible. There put
$ A_i=EE (x_i^top x_i), quad S=sum_(i=1)^d A_i. $
Each $A_i$ is positive semidefinite of trace one. The rows span $RR^d$, so $S$ is positive definite, and $tr S=d$.

Apply $S^(-1/2)$ on the right and normalize each row again to unit length. This operation preserves the closure: it is continuous on unit rows and on realized configurations amounts to composing the two invertible maps before normalization. The change in $ln G$ is
$ -ln det S - sum_i EE ln(x_i S^(-1) x_i^top) >= -ln det S, $
since $ln u<=u-1$ and $sum_i EE (x_i S^(-1) x_i^top)=tr(S^(-1) S)=d$. Maximality gives $det S>=1$. The arithmetic-geometric mean inequality for the eigenvalues now forces $S=I$.

*Determinant weight.* In this maximizing configuration set $Z=EE[(det D)^2]$. The mixed-discriminant inequality of Gurvits \[G, (1) and Theorem 4.1\] gives
$ Z = [t_1 dots t_d] det(sum_(i=1)^d t_i A_i) >= frac(d!,d^d). $
Here the brackets take the indicated coefficient, with no division by $d!$. The hypotheses are exactly positive semidefiniteness, unit traces and sum $I$; the individual matrices may be singular. Gurvits credits the real symmetric lower bound to Gurvits and Samorodnitsky \[GS\]. For the equality, the coefficient is linear in each matrix by the determinant expansion. Independence thus lets us replace $A_i$ by $x_i^top x_i$ and average afterwards. The determinant before averaging is then $det(D^top "diag"(t_1,dots,t_d) D)=(det D)^2 product_i t_i$.

= Finding large sets of replacements

Continue at the maximizer. Throughout, probabilities and expectations use the original weights on indices; we count bad choices with the additional weight $(det D)^2$ without changing the sampling law.

Fix a color $i$ and fix the other $k$ rows, in order, as a matrix $B$. They are independent as vectors. Put $Delta=sqrt(det(B B^top))$, so $0<Delta<=1$ by Hadamard's inequality. Fix a unit normal $n$ to their span. Each possible row $x$ of color $i$ has unique coordinates
$ x=a_x B+t_x n, quad w_x=a_x/t_x, quad u_x=sqrt(1+norm(w_x B)^2)=1/abs(t_x). $
Indeed $t_x!=0$ by the basis hypothesis, and $x$ has unit length. With $x$ as row $i$ we have $(det D)^2=Delta^2 t_x^2$.

Call $y$ a neighbor of $x$ if $t_y$ and $t_x$ have the same sign and
$ norm(w_y-w_x)_infinity < frac(u_x,2d). $
The radius depends on the center $x$. The reason for this choice is that the positive rescaling of $y$ to height $t_x$ gives
$ (t_x/t_y)y-x = t_x (w_y-w_x)B. $
Every coefficient on the right in the rows of $B$ has absolute value less than $1/(2d)$. Call $x$ bad if its neighbors have total weight less than $alpha_*$ in list $i$.

*Weighted overlap.* For each bad $x$ take the open cube $Q_x$ about $w_x$ of radius $u_x/(4d)$ in the maximum norm. Fix a sign of the height. At each $v in RR^k$, the total weight of bad rows of that sign with $v in Q_x$ is strictly less than $alpha_*$. In fact, if any such cubes contain $v$, choose one of them with largest $u_x$. Every other such center $w_y$ satisfies
$ norm(w_y-w_x)_infinity < (u_y+u_x)/(4d) <= u_x/(2d), $
so all the indices counted, including the chosen one, are neighbors of this bad row.

Integrate the overlap against the density
$ f(v)=(1+norm(v B)^2)^(-(k+2)/2), quad integral_(RR^k) f(v) dif v = kappa_k/Delta. $
The map $v mapsto v B$ has volume factor $Delta$ onto the row span. In polar coordinates there, the radial integral is $1/k$, since the derivative of $r^k (1+r^2)^(-k/2)$ is $k r^(k-1) (1+r^2)^(-(k+2)/2)$.

For $h$ uniform in $Q_x-w_x$, its coordinates are independent and centered with variance $u_x^2/(48d^2)$. The rows of $B$ are unit vectors, hence
$ EE [1+norm((w_x+h) B)^2]=u_x^2 (1+k/(48d^2)). $
By convexity of $s mapsto s^(-(k+2)/2)$ and the cube volume $(u_x/(2d))^k$,
$ integral_(Q_x) f(v) dif v >= (2d)^(-k) u_x^(-2) (1+k/(48d^2))^(-(k+2)/2) >= e^(-1/96) (2d)^(-k) t_x^2. $
The last inequality uses $k(k+2)=d^2-1$. Thus the integral of a cube controls exactly the squared height needed in the determinant weight.

Let $F_i$ be the event that the chosen row of color $i$ is bad relative to the other chosen rows. Sum the cube bound with the list weights, use the strict overlap bound for each sign and multiply by $Delta^2$. This gives
$ EE [(det D)^2 bold(1)_(F_i) | B] < 2 alpha_* e^(1/96) kappa_k (2d)^k Delta <= frac(d!, d^(d+1)). $
Strictness also holds if there are no bad rows. Averaging over $B$ and summing over $i$ bounds the total determinant weight of the union strictly below $d! / d^d <= Z$. Hence there is a transversal $D$ with no bad row. Retain in each color the neighbors of its row relative to the other rows of this fixed $D$.

*Simultaneous replacements.* Choose any retained transversal and rescale its rows positively as above, always using the original $D$ for the coordinates. Its new matrix is $(I+E)D$, with $E_(i i)=0$ and $abs(E_(i j))<1/(2d)$ for $i!=j$. The maximum absolute column sum $norm(E)_1$ is less than $1/2$. Write $b=(1,dots,1)$ as a row. The inverse series gives
$ norm(b (I+E)^(-1)-b)_infinity <= frac(norm(E)_1,1-norm(E)_1)<1. $
Thus $b (I+E)^(-1)$ is strictly positive in each coordinate, and multiplying it by the new matrix gives the same nonzero vector $b D$ for every choice. Positive rescalings do not affect these open cones.

This proves the assertion at the maximizing configuration. By openness, the same retained indices and common vector work at a sufficiently close configuration realized by some invertible $T$. Undoing the unit rescalings and multiplying the common vector on the right by $T^(-1)$ proves Proposition 2 for the input lists. #h(1fr) $square$

= A larger fraction by translating the replacement sets

The cubes lose volume twice: a small box ensures compatibility with every other row, and overlap uses a box of half the radius. We instead choose one random reference frame and asymmetric sets close in volume on the exponential scale to simplices. A second change balances the sampling laws against the determinant. The sampling weights and the fractions retained in the conclusion must be distinguished.

*Theorem 2′.* In Proposition 2 one may replace $alpha_*$ by $alpha_+$ below. With natural logarithms put
$ L=4 ln d, quad tau=L/k+8 L^2 sqrt((ln d)/d), quad b=1/(1+4(1+L)tau), $
$ eta=frac(b L (3+8 sqrt(ln d)),sqrt(d)), quad G_0=frac(d!,d^d), quad alpha_+=frac(sqrt(G_0) b^k,4 e d^(5/2) k! kappa_d (1+eta)^d). $
Here $b->1$ and $eta->0$; the point of the constants is uniform validity, not optimization in small dimensions.

== Balancing the sampling laws

Write $p_i$ for the original law on indices of color $i$. For auxiliary laws $q_i$ and a configuration in the compact closure of normalized rows $x$, draw a transversal matrix $D$ with independent rows of laws $q_i$. Put
$ Z=EE_q (det D)^2, quad R_i(x)=EE_(q_(-i)) (det D_(i <- x))^2, $
where the subscript means to substitute $x$ in row $i$. We claim one can arrange
$ Z >= G_0, quad q_i(x)sqrt(R_i(x)) <= p_i(x)sqrt(Z) $
simultaneously for all indices. We use $x$ to label the index even in case of repeats.

For a transversal $J$ let $p_J$ and $q_J$ denote its probabilities under the two product laws. Over the compact closure of unit-row configurations in Proposition 2 and the product of closed probability simplices for the $q_i$, maximize
$ Phi=frac(product_J w_J^(2p_J),Z), quad w_J=q_J (det D_J)^2, quad Z=sum_J w_J. $
Define $Phi=0$ at $Z=0$. This makes the function continuous since $0<=Phi<=Z$. A positive value is possible at the original configuration, so at a maximum every $w_J$ is positive. Let $mu_J=w_J/Z$. Vary one $q_i(x)$ by multiplying by $e^t$ and renormalizing that color. The derivative of $ln w_J$ at zero is the indicator of that index in $J$ minus $q_i(x)$. Thus stationarity gives $2p_i(x)-q_i(x)-mu_i(x)=0$, or
$ q_i(x)(1+R_i(x)/Z)=2p_i(x). $
The pointwise bound follows from $2sqrt(Z R_i(x))<=Z+R_i(x)$.

Set $S=sum_i EE_(q_i) x^top x$ and $P=S^(-1)$ as in Proposition 2. Normalize each $x P^(1/2)$ to unit length and simultaneously multiply $q_i(x)$ by $x P x^top/t_i$, where $t_i=EE_(q_i) x P x^top$. This remains in the compact domain. Each $w_J$, and hence $Phi$, is multiplied by the same factor $det P/(product_i t_i)$. As $sum_i t_i=d$ and $tr S=d$, this factor is at least $1/det S>=1$. Maximality forces $det S=1$ and $S=I$. The mixed-discriminant inequality in Proposition 2 now gives $Z>=G_0$.

*Paying for one determinant factor.* With the other rows $B$ fixed, let $a_B$ be the cofactor column such that $det D=x a_B$. Define $Q_i=EE_(q_(-i)) a_B a_B^top$, and let $ell_B=a_B^top Q_i^+ a_B$, using the inverse on the range and zero on the kernel. Each sampled $a_B$ is in the range, by the formula for the quadratic form on kernel vectors. Taking traces gives $EE ell_B=dim(im Q_i)<=d$. By Cauchy–Schwarz, $abs(x a_B)^2<=(x Q_i x^top)ell_B=R_i(x)ell_B$. Hence
$ q_i(x) abs(det D) <= p_i(x)sqrt(Z ell_B). $
This converts one determinant factor and the row law, leaving the other rows independent under their auxiliary laws.

== Shifted cells with simultaneous compatibility

Use $k$ coordinates indexed by $j!=i$, adjoining a zero in position $i$ when multiplying by a $d$-row matrix. Let
$ K_i=\{z: z_j=(b/d)(1-r_j) " for " j!=i, quad 0<=r_j<=L, quad k-1<=sum_(j!=i)r_j<=k\}. $
Each cell is convex and contains zero, $0<=sum_j z_j<=b/d$, $z_j<=b/d$ and $abs(z_j)<=b L/d$. The common $k$-volume satisfies
$ V>= (b/d)^k frac(k^k,k!) (1-e^(-1)-k e^(-L)) >= frac(b^k,2e k!). $
Indeed the inner simplex removes at most the fraction $(1-1/k)^k$ and each cap at most $max(0,1-L/k)^k$. Use $k e^(-L)<=1/8$ and $(k/d)^k>=1/e$.

Independently of the basis draw independent uniform $z^((i)) in K_i$. Put $S_(i dot)=-z^((i))$ and trim to
$ H_i=\{z in K_i:norm(z S)_infinity<=b^2 tau/d\}. $
Since $z_i=0$ throughout $K_i$, this set is independent of the shift in its own row. It is convex and contains zero. Suppose $z^((i)) in H_i$ for every $i$. Write $M=I+S$. We claim that for every matrix $Y$ with rows in the respective $H_i$, the rows of $(M+Y)D$ have the same vector $bold(1)^top M D$ in their open cone, with $bold(1)$ the column of ones.

Here is a minimum principle proving the claim. Every entry of $S^2$ and $Y S$ has absolute value at most $b^2 tau/d$. For a column $x$, put $m=M x$. From $x=m-S m+S^2 x$ we get
$ norm(x)_1 <= C norm(m)_1, quad C=frac(1+b L,1-b^2 tau), quad delta=b^2 tau C <= (1-b)/3. $
Indeed $b(1+L)tau=(1-b)/4$ and $b^2 tau<=1/4$. Suppose $x!=0$ and $(M+Y)x>=0$ coordinatewise. If $sum_j m_j<=0$, the minimum $m_i$ is negative, since $m!=0$. Then $norm(m)_1<=-2d m_i$ by summing $abs(m_j)<=m_j-2m_i$. Also
$ (Y m)_i=m_i sum_j Y_(i j)+sum_j Y_(i j)(m_j-m_i)<=-b m_i, quad abs((Y S x)_i)<=-2delta m_i. $
This gives $0<=((M+Y)x)_i<= (1-b-2delta)m_i<0$, a contradiction. Thus $sum_j m_j>0$. Applying this to both signs of a putative kernel vector shows that $M+Y$ is invertible. Applying it to the inverse images of the coordinate vectors gives $bold(1)^top M (M+Y)^(-1)>0$ entrywise. This proves the claim.

*Cost of trimming.* For every fixed $B$ of unit rows and every fixed choice of the other shifts in their cells, the uniform own shift $z=z^((i))$ satisfies
$ Pr(z in.not H_i)<=2d^(-7), quad Pr(norm(z B)>eta)<=d^(-8), $
where the zero coordinate is omitted in $z B$. Apply an independent uniform permutation to the other $k$ coordinates, leaving the distribution unchanged, and condition on the original values. If a swap changes a function by at most $c$, the successive exposure martingale has increments bounded by $c$: couple completions by one swap. The one-sided tail at $t$ is at most $exp(-t^2/(2k c^2))$ by the bounded-increment inequality (apply the conditional exponential moment bound $exp(lambda^2 c^2/2)$ and optimize).

For one coordinate of $z S$ the mean has magnitude at most $b^2 L/d^2$ and the swap bound is $2 b^2 L^2/d^2$. Use $t=(8 b^2 L^2/d)sqrt((ln d)/d)$ and sum both tails over the $d$ coordinates. For $norm(z B)$ the swap bound is $2b L/d$, since the coordinate range has length at most $b L/d$. The mean vector has norm at most $b/d$. For $k>=2$ the centered permutation covariance is a scalar times projection perpendicular to the ones vector, by symmetry and fixed sum. The scalar is $sum_j (z_j-bar(z))^2/(k-1)<=2b^2 L^2/d^2$ over the permuted positions, by taking the trace. Thus the expected squared deviation after multiplication by $B$ is at most $2k b^2 L^2/d^2$, since its squared Frobenius norm is $k$. For $k=1$ the deviation vanishes. The mean norm is at most $3 b L/sqrt(d)$; take $t=8 b L sqrt((ln d)/d)$.

== Counting cells of small original mass

Fix $i$, the other rows $B$, and the other shifts. Use the projective coordinates of Proposition 2. For the sampled row $x$ put $sigma="sgn"(t_x)$ and choose the translated center $v=w_x-sigma u_x z^((i))$. Retain the indices $y$ of the same sign satisfying
$ u_y<=u_x, quad z_y(v):=sigma(w_y-v)/u_y in H_i. $
If the shift survives trimming, this includes $x$. Moreover
$ (t_x/t_y)y=x+(-z^((i))+(u_y/u_x)z_y(v))B. $
The positive multiple of $z_y(v)$ belongs to $H_i$ by convexity and the presence of zero. Thus all choices together have exactly the matrix form just proved sufficient.

Call the draw light if the retained $p_i$-mass is less than $alpha$. At fixed sign and center $v$, the total $p_i$-mass of light $x$ with $z_x(v) in H_i$ is below $alpha$: take the largest $u_x$ among them. All are retained for this one index. This ordering at a common center avoids shrinking the body for overlap, even with atoms.

Let $F_i$ be lightness together with $z^((i)) in H_i$ and $norm(z^((i)) B)<=eta$. Change variables from the own shift to $v$, with density $1/(V u_x^k)$. On this event $sqrt(1+norm(v B)^2)<=(1+eta)u_x$. Since $abs(det D)=Delta/u_x$ and $k+1=d$, the preceding overlap estimate on both signs gives, with other rows and shifts still fixed,
$ sum_x p_i(x) abs(det D) Pr_z(F_i | x) <= frac(2alpha Delta (1+eta)^d,V) integral_(RR^k) (1+norm(v B)^2)^(-d/2) dif v = frac(alpha (1+eta)^d d kappa_d,V). $
Indeed the volume factor of $B$ is $Delta$ and the remaining integral is the area of a unit hemisphere by central projection: the map $w mapsto (w,1)/sqrt(1+norm(w)^2)$ has area factor $(1+norm(w)^2)^(-d/2)$.

Pay for the other determinant factor by the cofactor inequality and average, using $EE sqrt(ell_B)<=sqrt(d)$. Thus
$ EE_(q,z) [(det D)^2 bold(1)_(F_i)] <= sqrt(Z d) frac(alpha (1+eta)^d d kappa_d,V). $
Tilt the product law by $(det D)^2/Z$, keeping the shifts independent. For $alpha=sqrt(G_0)V/(2d^(5/2) kappa_d (1+eta)^d)$ the union of all $F_i$ has probability at most $sqrt(G_0)/(2sqrt(Z))<=1/2$. The discarded shift events cost at most $2d^(-6)+d^(-7)<1/3$, uniformly conditionally on the basis. There is a choice working for every color. Transfer the strict conclusion by openness as in Proposition 2, then undo the common linear map and the positive rescalings. The volume estimate gives $alpha>=alpha_+$, proving Theorem 2′. #h(1fr) $square$

*What the determinant estimate loses.* Take one orthonormal frame per color with uniform weights and independent generic rotations. All transversal determinants are nonzero almost surely. At the original configuration and $q=p$ each second moment is $I/d$, so $Z=G_0$ and $R_i(x)=G_0$ for every unit $x$ by rotational invariance of the other second moments. This is a maximizer of $Phi$, not just a stationary point. Indeed $mu_i=p_i$ here. For any other positive choice write $f_J=w'_J/w_J$. For a realized normalization, $ln f_J$ is a constant plus one function per index by determinant multiplicativity. Hence $EE_mu ln f=EE_p ln f$, also in the closure by continuity. The common expectation is nonpositive: the probability ratios contribute at most zero by Jensen, and the squared determinant ratios also do by Hadamard applied to each entire orthonormal frame after the linear map, before unit normalization. Explicitly $sum_i EE_(p_i) ln norm(x T)^2>=ln((det T)^2)$, with the right side denoting the log of the squared determinant. Thus
$ ln(Phi'/Phi)=2 EE_p ln f-ln EE_mu f<=EE_p ln f<=0. $
Yet retaining even a singleton per color gives fraction $1/d$ on these lists. The loss is in the estimate, not in selection itself.

*A mixed-minor shortcut fails.* In the normalization of Proposition 2 one might try to obtain a square root gain by keeping $Delta$ in the conditional bound and estimating $EE Delta^2<= d Z$. Even commuting second moments need not satisfy this. For $d=3$ take the diagonals of $A_1,A_2,A_3$ to be the rows of
$ frac(1,20) mat(7,7,6;13,0,7;0,13,7). $
Row and column sums are one after division. The three squared cofactor expectations for the first row are $(91,91,169)/400$ by expanding the two-row minors. Thus $EE Delta^2=351/400>3Z=3 dot 2288/8000$. To meet the basis hypothesis, mix each matrix slightly with $I/3$, preserving the strict inequality by continuity. For each new $A_i$ take the columns of $A_i^(1/2) O_i$ for independent uniform orthogonal matrices $O_i$, and normalize each column, assigning it its squared length as probability. The second moments are exactly the prescribed matrices. All transversals are bases almost surely, by independence across colors and invertibility of the square roots. The identity maximizes the radial objective of Proposition 2. Indeed for a positive definite $P$ the gain in its logarithm is $ln det P-sum_i EE ln(x P x^top)<=0$: diagonalize $P$, apply concavity of log to each unit row, and use the fact that the moments sum to $I$. This example rules out that particular comparison, not a polynomial loss in place of $d$.

= A polynomial remainder in the lower bound

*Theorem 2″.* There is an absolute constant $C_0$ such that, for all sufficiently large $d=k+1$, the conclusion of Proposition 2 holds with
$ alpha_1=frac(sqrt(G_0),d^(C_0) k! kappa_d). $
In particular $c_k >= (2 pi k)^(-k/2) k^(-O(1))$. The improvement over Theorem 2′ is in the remainder, not in the limiting base. We keep the balanced laws, but parameterize the common frame by its inverse and bias the shifts to control the density under central projection.

== A different frame

In this section take $b=1-A/d$ for a sufficiently large absolute $A$, and then $d>=2A$. Use the cells $K_i$ of Theorem 2′ without the upper cap $L$ on $r_j$. Their uniform laws are $nu_i$, and their volume is
$ V=frac((b k/d)^k,k!)(1-(1-1/k)^k), $
between constant multiples of $1/k!$ depending only on $A$. Let $C$ have shift rows $c_i in K_i$, and put $N=I+C$. Fix row $i$ and order it first in the following block notation:
$ N=mat(1,c;a,U), quad z=c U^(-1), quad l=U^(-1) a. $
In particular $U$ does not depend on $c$. The following discussion is on an event on which $N,U$ are invertible, all row and column norms of $C$ are at most $R/sqrt(d)$ and $norm(U^(-1))_"op"<=R'$ uniformly for all $i$. The absolute constants $R,R'$ will be independent of $A$.

For the same $B,x,sigma$ as before take $v=w_x-sigma u_x z$. Retain same-sign $y$ with
$ u_y<=u_x, quad c_y=sigma(w_y-v)U/u_y in K_i, quad norm(c_y)<=R/sqrt(d). $
Here we identify $K_i$ with its coordinates outside $i$. At the original row $c_x=c$. Put $c'=(u_y/u_x)c_y$. The positively rescaled replacement has coefficient row $r_i$ in the basis $D$, where
$ r_i=(1,(c'-c)U^(-1)), quad r_i N=(1+(c'-c)l,c'). $
The first coordinate of the last row is at least $1-2R^2 R'/d>b$ if $A>2 R^2 R'$. Its other entries have nonnegative sum and are each at most $b/d$. Thus any simultaneous choice gives a matrix $J$ of rows $r_i N$ with row sums greater than $b$ and off-diagonal entries at most $b/d$. If $x!=0$, $J x>=0$ and $sum_j x_j<=0$, at a negative minimum $x_i$ one gets $(J x)_i<=x_i(sum_j J_(i j)-b)<0$ by subtracting $x_i$ from the coordinates. As in Theorem 2′ this gives $bold(1)^top J^(-1)>0$. Since the replacement matrix is $J N^(-1) D$, the common ray is $bold(1)^top N^(-1) D$.

== Biasing the shifts

Condition on any fixed matrix $D$ of unit rows $x_i$. Draw the rows independently with densities relative to $nu_i$ given by
$ g_i(D,c_i)=h(d ⟨ x_i,c_i D ⟩)/Z_i(D), quad h(t)=1/(1+e^(-t)), $
with $Z_i$ the normalizing integral. We first give estimates uniform in $D$, also valid with row norms at most one. The symbol $C$ denotes only the shift matrix here; implicit constants are absolute.

*The densities are bounded.* Conditional on $s=sum_j r_j in [k-1,k]$, write $r_j=s E_j/sum_l E_l$ on the $k$ positions, using independent mean-one exponential variables. This is uniform on the simplex, by changing variables to their sum and proportions. Put $a_j=⟨ x_i,x_j ⟩$ and $T=sum_j (a_j-bar(a))(E_j-1)$, with mean $bar(a)$ of the $a_j$ over these positions. Then
$ d ⟨ x_i,c_i D ⟩=b((k-s)bar(a)-s T/(sum_j E_j)). $
Independence and the fourth centered exponential moment nine give $EE T^4<=9(EE T^2)^2$. If the variance is nonzero, interpolation gives $EE abs(T)>=sqrt(EE T^2)/3$. Its negative part has half this mean; Cauchy–Schwarz yields $Pr(T<=0)>=1/36$. The zero-variance case is immediate. Therefore $Z_i>=h(-1)/36$, as the argument on that event is at least $-1$.

*Moment and tail bounds.* Under the biased law,
$ EE(c_i^top c_i) ≼ O(d^(-2)) I, quad EE abs(d c_(i j))^8=O(1). $
Indeed the shell law is dominated by a constant times the uniform law on the full simplex $sum r_j<=k$. Under that law $EE r_j=k/d$, $EE r_j^2=2k^2/(d(d+1))$ and $EE r_j r_l=k^2/(d(d+1))$ for distinct indices, by integration of monomials. The centered covariance is bounded by $I$ and the mean of the vector with entries $1-r_j$ has squared norm $k/d^2$. The marginal tail is at most $e^(-t)$ at $t>=0$ for each $r_j$. The bounded density transfers the estimates.

We record the concentration details for the dimension dependence. For at most $d$ independent centered Euclidean vectors with uniformly bounded eighth norm moments, their sum has norm at most $O(sqrt(d ln d))$ except with probability $O(d^(-2))$. Indeed the sum of an independent copy has norm $O(sqrt(d))$ with probability at least half by its second moment. Subtract that copy. The differences admit independent random signs by symmetry. Their squared norms sum to $O(d)$ except with probability $O(d^(-2))$: the centered sum of independent squared norms has fourth moment $O(d^2)$ by expansion. Conditional on these vectors the signed sum has mean norm $O(sqrt(d))$, and changing a sign costs at most twice the corresponding norm. The bounded-increment estimate used in Theorem 2′, with the sum of squared costs in the denominator, gives the asserted tail. The independent-copy event transfers it back with a factor two.

With probability bounded below uniformly in $D$, all of the following hold, for a large enough absolute $R$:
$ max_i max(norm(c_i),norm(C_(bullet i)))<=R/sqrt(d), quad norm(C^2)_F<=1/4, quad norm(C D)_F<=R, quad max_i norm(c_i D)<=R sqrt((ln d)/d). $
Indeed the fourth-moment estimate for sums of centered squares applies down each column after multiplying entries by $d$. For each row use the exponential representation: $sum E_j^2=O(d)$ and $abs(sum E_j-k)=O(sqrt(d ln d))$ with the same $O(d^(-2))$ exceptions, by the preceding estimates. The vector estimate for $sum_j(E_j-1)x_j$ then gives the last bound by substituting $r_j=s E_j/sum_l E_l$; the constant density bound transfers each row event before a union bound. Finally $EE norm(C D)_F^2=O(1)$ by the second moment matrix bound. Since $c_(i i)=0$, conditional on all other rows the same bound gives $EE norm(c_i C)^2<=O(d^(-2)) EE norm(C)_F^2$ after averaging. Thus $EE norm(C^2)_F^2=O(1/d)$; Markov gives the two Frobenius bounds simultaneously with the rest.

On this event $N$ has bounded inverse by $N(I-C)=I-C^2$. For $T=U-I$ the matrix $T^2$ is a principal submatrix of $C^2$ minus $a c$, so its operator norm is at most $1/4+R^2/d$. Also $norm(T)_"op"<=R$, giving a uniform bound $R'$ on the inverse of $U$. Moreover $norm(T B)_F=O(1)$ by removing the own row of $C D$ and subtracting $a x_i$. Hence $c-z=c U^(-1)T$ gives $norm(z B)=O(sqrt((ln d)/d))$.

For each $i$, except with additional total probability $o(1)$, we also have
$ d abs(⟨ x_i,(c-z) B ⟩)=O(ln d). $
Condition on the other rows, so $U^(-1) T B x_i^top$ is a fixed vector of bounded norm whenever the preceding bounds on $U^(-1),T B$ hold. For any fixed column $v$ of norm at most one, $d abs(c v)=O(ln d)$ except with probability $O(d^(-2))$. To see this use the exponential representation with $a_j=v_j$: for $t=plus.minus 1/4$ the centered sum $sum_j(v_j-bar(v))(E_j-1)$ has bounded exponential moment at $t$, since $-u-ln(1-u)<=2u^2$ for $abs(u)<=1/2$ and $sum_j(v_j-bar(v))^2<=1$. The denominator $sum E_j$ is at least $k/2$ outside the stated exception. Transfer by bounded density and sum over $i$.

== Comparing the other rows' densities

There is one dependence to account for. When the basis row $x_i$ changes, the densities of the other shifts change too. Write $L_i(x_i)=sum_(j!=i) ln g_j(D,c_j)$. At the actual $x_i$ its gradient is a sum of independent centered vectors: differentiating each normalizing integral gives the centering. The eighth moments of their norms are bounded since $abs((ln h)')<=1$ and $EE abs(d c_(j i))^8=O(1)$. Thus simultaneously for all $i$ we have $norm(nabla L_i(x_i))=O(sqrt(d ln d))$ except with probability $o(1)$. Throughout the unit ball the Hessian satisfies
$ norm(nabla^2 L_i)_"op"<=O(d+sum_(j!=i) (d c_(j i))^2)=O(d) $
on the column event. Indeed the log numerator contributes a bounded second derivative times $(d c_(j i))^2$, while each log normalizer has bounded second derivative by the first two moments under $nu_j$, bounded derivatives of $h$, and the uniform positive lower bound. Differentiation is justified by compact support at each fixed dimension.

At the integration center put $u_v=sqrt(1+norm(v B)^2)$ and $tilde(x)=sigma(n+v B)/u_v$, with $n$ the unit normal of the projective coordinates. Then $u_v/u_x=norm(x_i-z B)$ and $norm(tilde(x)-x_i)<=2norm(z B)$. Taylor's inequality gives
$ product_(j!=i) g_j(D,c_j) <= d^(O(1)) product_(j!=i) g_j(tilde(D),c_j), $
where $tilde(D)$ replaces row $i$ by $tilde(x)$. At fixed $v,B,sigma$ these comparison densities no longer depend on the original candidate row. For the own density, $h(t)<=e^t$ and $ln(1+t)<=t$ give
$ g_i(D,c_i)(u_v/u_x)^d <= frac(36,h(-1)) exp(d ⟨ x_i,(c-z)B ⟩+(d/2)norm(z B)^2)<=d^(O(1)). $
This is why the bias uses the original shift, not its product with the inverse of a random matrix.

Call the simultaneous good event $cal(G)$; it has probability bounded below by an absolute constant conditional on any basis. For a light row, meaning retained original mass below $alpha$, integrate only over this event. The change of variables from $c$ to $v$ now gives a factor $abs(det U)/(V u_x^k)$. Hadamard bounds $abs(det U)<=(1+R^2/d)^(k/2)$ by the row-norm event and zero diagonal of $C$. Multiplying by $abs(det D)=Delta/u_x$ and using the two density comparisons leaves at most $d^(O(1)) Delta u_v^(-d)/V$ times the other comparison densities. At fixed $v,sigma,B$ and other shifts the largest-$u_x$ light index again captures all counted indices, since the only dependence in the test is the cutoff and each own shift satisfies its norm bound. Their total original mass is below $alpha$. Drop the event restrictions after this bound: for each $v,sigma,B$ the other comparison densities integrate to one. Singular $U$ contributes nothing on the good event. The same hemisphere integral as before gives
$ sum_x p_i(x) abs(det D) Pr(cal(G) " and light in row " i | D) <= d^(O(1)) alpha d kappa_d/V. $
Apply the cofactor bound, divide by $Z$ and take the union over colors. With $alpha=sqrt(G_0)/(d^(C_0) k! kappa_d)$ for sufficiently large absolute $C_0$, the probability of any light row on the good event is smaller than the probability of the event. Transfer by openness as before. This proves the claim. #h(1fr) $square$

= The upper exponential base on diffuse instances

*Theorem 2‴.* In Proposition 2 suppose that after one common invertible linear map and normalization to unit rows, the following holds. In each color, after deleting any indices of total weight at most $2/d^3$, the convex hull of the remaining rows and their negatives has volume at least $kappa_d e^(-ell)$, with $ell=o(d)$ uniform in the color and deletion. Then each color can retain fraction
$ e^(-o(d))/(k! kappa_d) $
with a common open-cone ray. This gives the upper exponential base $sqrt(e/(2 pi))$ as a lower bound under the stated hypothesis. In particular, for affine probability laws whose normalized lifts have density at most $M=e^(o(d))$ relative to spherical area probability, the same fraction works for closed rainbow simplices. No lower density or second-moment bound is needed for this measure assertion. We give matching examples below.

== A cap on exceptional rows

We start with a higher power of the determinant. Take $m$ even, $m=d(ln d)^2+O(1)$, and $C=d^3$. Write $p_i$ for the original probabilities and minimize over $a_i(x)>=0$ the function
$ ln Z+C sum_i EE_(p_i) a_i, quad q_i(x)=p_i(x)e^(-a_i(x)), quad Z=sum_D abs(det D)^m product_i q_i(x_i). $
The $q_i$ are subprobabilities. Jensen bounds the objective below by $m EE_p ln abs(det D)+(C-1)sum_i EE_(p_i) a_i$, giving attainment. Write $pi_0$ for the probability obtained by dividing the summands in $Z$ by $Z$, and set
$ F_i(u)^m=Z^(-1) sum_B q_(-i)(B) abs(det(u,B))^m, $
where $q_(-i)$ is the product over the other rows, and $det(u,B)$ uses row $u$ in position $i$. These are seminorms $F_i$ by Minkowski. The derivative in $a_i(x)$ is $C p_i(x)$ minus the corresponding marginal mass of $pi_0$. Thus
$ g_i(x):=q_i(x)/p_i(x)=min(1,C/F_i(x)^m), quad (pi_0)_i(x)=p_i(x)min(C,F_i(x)^m). $
In particular $a_i>0$ on original mass at most $1/C$. Elsewhere $F_i<=C^(1/m)<=2$ for large $d$.

== A large enough normalizer

Put $s=m/2$, $N=binom(d+s-1,s)$ and let $T(x)$ be the column of monomials of degree $s$. Let $A_i=sum_x q_i(x)T(x)T(x)^top$. The $q_i$-integral of $T(x)^top A_i^+ T(x)$ is at most $N$ by taking traces. Keep indices with $a_i=0$ and this quantity at most $C N$. Their $p_i$-mass is at least $1-2/C$. For every homogeneous polynomial $P$ of degree $s$, Cauchy–Schwarz on the range gives $abs(P(x))^2<=C N sum_y q_i(y) abs(P(y))^2$ at each kept index. Apply this successively in all rows to the $s$th power of the determinant. Passing to the symmetric convex hulls $K'_i$ of kept rows by multilinearity gives
$ max_(x_i in K'_i) abs(det D) <= (C N)^(d/m) Z^(1/m). $

For convex bodies in the unit ball the determinant maximum is at least $product_i(abs(K'_i)/kappa_d)^(1/d)$. This is Chen's inequality \[C, (2.27)\]; see also \[GMP, Lemma 3.4\] for equality. We recall the argument. Indeed simultaneous Steiner symmetrization in any direction does not increase this maximum: for fixed projections the determinant is linear in the fiber heights, and centering each interval cannot increase the absolute maximum. Among tuples in the unit ball with these volumes and determinant maximum no larger than before, minimize the sum of the integrals of squared norm. A minimum exists by subsequential uniform convergence of support functions (uniformly bounded and Lipschitz); the resulting Hausdorff convergence preserves determinant maxima by continuity, and volumes and moments by pointwise convergence off the limiting convex boundaries. Centering fibers preserves containment in the ball and decreases this sum strictly unless they were already centered almost everywhere. Consequently every body is invariant under every central hyperplane reflection, since convex bodies agreeing almost everywhere coincide. They are concentric balls, proving the assertion by orthogonal choices. Thus
$ Z^(1/m)>=(C N)^(-d/m)e^(-ell)=e^(-o(d)), $
since $ln N=O(d ln ln d)$. This estimate uses large determinants on the retained restrictions, not just on the original support.

== Choosing shifts by volume

Use $K'_i$ from the leverage step. It lies in the unit ball, has volume at least $kappa_d e^(-ell)$ and satisfies $F_i<=2$ throughout by convexity and symmetry. Now center the shift body $K_i$ of Theorem 2′ by subtracting its centroid, obtaining $Q$. Permutation symmetry makes the subtracted entries equal and nonnegative with sum at most $b/d$. Thus $Q$ has the same volume $V$, contains zero, and its entries are at most $b/d$ in value and $b L/d$ in magnitude. The coordinate sum lies in $[-b/d,b/d]$. Set $h=(ln d)^(-3)$ and $t=d^(-3)$.

For every fixed matrix $B$ of the other unit rows there is a probability law on $Q$ such that
$ z B in h K'_i, quad norm(EE z)<=t, quad "density relative to uniform" <= D_0=e^(o(d)), $
uniformly in $B$ and $i$. To prove this fix any unit coefficient column $u$. Let $Z_0$ be uniform on $Q$, and independently let $Y$ be uniform on $A=h K'_i times [-t,t]$. The density $f$ of $(Z_0 B,Z_0 u)+Y$ is log-concave by Prékopa's marginal theorem \[Pr\], applied to the indicator of the joint convex constraints on the argument and the shift. It has barycenter zero. Jensen for $ln f$ and convexity of $x ln x$ on its support give
$ f(0)>=exp(integral f ln f)>=1/abs("supp" f). $

The image $Z_0 B$ lies in the ellipsoid $E$ obtained by applying $B$ to a ball of radius $L/sqrt(d)$, whose squared semiaxes sum to at most $L^2$ since $norm(B)_F^2=k$. Write $H$ for the positive semidefinite matrix giving its squared support function. The first $d$ support coordinates of the convolution lie in $E+h B_2^d$ with $B_2^d$ the unit ball. Its squared support function is bounded by the quadratic form of $(1+lambda)h^2 I+(1+1/lambda)H$, using $lambda=L/(h sqrt(d))$. Comparing volumes with this outer ellipsoid and using $ln(1+x)<=x$ gives
$ ln frac(abs(E+h B_2^d),kappa_d h^d)<=d lambda/2+L^2/(2lambda h^2)=o(d). $
The last coordinate ranges in an interval of length at most $2(t+L/sqrt(d))$. Therefore, by symmetry of $A$,
$ Pr(Z_0 B in h K'_i, abs(Z_0 u)<=t)=abs(A) f(0)>=e^(-o(d)). $
Choose a common upper bound $D_0=e^(o(d))$ for the reciprocal probabilities. The means of laws on $Q$ satisfying the support and density requirements form a compact convex set: laws on the compact body have weakly convergent subsequences, and domination by $D_0$ times the uniform law passes to the limit by testing continuous nonnegative functions. If the nearest mean to zero had norm greater than $t$, its unit direction $u$ would separate every mean from the ball of radius $t$. Conditioning $Z_0$ on the displayed event contradicts this. Thus the desired law exists. Only finitely many choices of $B$ occur.

== Count before trimming

Sample $D$ by $pi_0$ and, conditional on $D$, draw shifts independently from these laws. Initially use the retention test of Theorem 2′ with the entire $Q$ in place of $H_i$. In particular lightness (original retained mass below $alpha$) depends only on $D$ and the own shift. The other shift laws may depend on the candidate row, but integrate to one before we vary it. We have $norm(z B)<=h$ and $F_i(z B)<=2h$. At a fixed translated center direction $theta=(x-z B)/norm(x-z B)$ the original $p_i$-mass of light indices covering it is below $alpha$ for fixed $B$: the direction determines the sign and projective center, so the largest-cutoff argument applies. The seminorm inequality gives
$ g_i(x)<= C ((1+2h)/(1-h))^m min(1,F_i(theta)^(-m)), $
since $F_i(theta)<=(F_i(x)+2h)/(1-h)$; at zero interpret the minimum as one. Radial projection of the plane with tangent rows $B$ has area Jacobian $abs(det D)/norm(x-z B)^d$: its volume factor is $Delta$, multiplied by the absolute normal component of $theta$ and divided by $norm(x-z B)^k$. Thus with ordinary surface area $dif S$,
$ abs(det D)^m dif z=norm(x-z B)^(k+m) abs(det(theta,B))^(m-1) dif S(theta). $
After summing the light masses, discard the event restrictions. Average over the other rows by Hölder, using $sum_B q_(-i)(B)<=1$:
$ sum_B q_(-i)(B) abs(det(theta,B))^(m-1)<=Z^((m-1)/m) F_i(theta)^(m-1). $
The seminorm factor cancels because $t^(m-1) min(1,t^(-m))<=1$. Integrating over the sphere covers both signs. The counted light probability for each color is at most
$ frac(alpha d kappa_d,V Z^(1/m)) D_0 C ((1+2h)/(1-h))^m (1+h)^(k+m). $
Take this equal to $1/(2d)$. We have $m h=o(d)$, $V>=e^(-o(d))/k!$, and both $D_0$ and $Z^(-1/m)$ are at most $e^(o(d))$, so $alpha=e^(-o(d))/(k! kappa_d)$.

Now trim the candidates. Put $S_(i dot)=-z^((i))$ as in Theorem 2′. Conditional on $D$ and the own shift, each candidate vector $v in Q$ from the retention test is fixed. Since $v_i=0$, each coordinate of $v S$ is a sum of independent variables of magnitude at most $b^2 L^2/d^2$ and has mean of magnitude at most $b L t$. For all large $d$ the latter is at most $b^2 tau/(2d)$. Hoeffding's inequality and the definition of $tau$ give
$ Pr(norm(v S)_infinity>b^2 tau/d)<=2d exp(-tau^2 d/(8L^4))<=2d^(-7). $
This also holds for the own shift. By averaging over the candidates with their original masses and using Markov, the probability of discarding more than half their total mass is at most $4d^(-7)$. A union bound therefore leaves a simultaneous choice with every shift passing and every retained mass at least $alpha/2$ after trimming. Contraction toward zero respects both $Q$ and the trimming test. In the minimum principle of Theorem 2′, the possibly negative row sum changes the estimate on $(Y m)_i$ to $-(b+b/d)m_i$ at a negative minimum. The argument still works since $1-b-2delta> b/d$ for large $d$. This proves the finite claim. #h(1fr) $square$

== Density consequences and sharpness

Suppose in a common normalization that each unit row law $X_i$ has a coupling within distance $xi$ of a spherical law $U_i$ of density at most $M=e^(o(d))$. Changes of signs are allowed in checking the coupling, since we use it only for symmetric convex hulls and even one-row tests. Let $K$ be any hull in the theorem's hypothesis. For $xi=o(1/(M sqrt(d)))$, it contains the ball of radius $r=c_1/(M sqrt(d))$ about zero for a small absolute $c_1>0$. Indeed each strip $abs(U_i dot v)<=r+xi$ for unit $v$ has probability $O(M sqrt(d)(r+xi))$ by the one-coordinate spherical density, proportional to $(1-u^2)^((d-3)/2)$ with normalizing constant $O(sqrt(d))$. Thus each support value is at least $r$. Alternatively if $EE X_i^top X_i ≽ c I/d$ with fixed $c>0$, the remaining directional second moments are at least $c/d-2/d^3$, so we can use $r=sqrt(c/(2d))$ with $xi=d^(-2)$. In either case $K+xi B_2^d subset.eq (1+xi/r) K$ contains spherical measure at least $1/(2M)$ by coupling. Taking radial segments gives
$ abs(K)/kappa_d >= (2M)^(-1)(1+xi/r)^(-d)=e^(-o(d)). $
This includes $xi=d^(-2)$ without second moments whenever $M=o(d^(3/2))$.

For actual affine laws with the density bound on normalized lifts, work at each fixed dimension. Partition the lifted sphere into finitely many cells of diameter at most $xi<=1/(M d^2)$, dropping null cells. Choose representatives from the corresponding affine points in each cell, assigning the cell masses. They can be chosen so all transversals are bases since hyperplanes are null. Along refinements with $xi$ tending to zero the preceding volume lower bound is uniform. Representatives converge in affine coordinates pointwise almost surely because inverse projection is continuous on the open hemisphere, also after undoing an invertible normalization. The lift of any closed ball of radius $R$ is compact inside the lifted open ball of radius $R+1$, so all sufficiently fine cells meeting the former lie in the latter. Thus representatives stay uniformly bounded there, and the Borel transfer below applies off the null set of discarded cells. This proves the measure assertion.

*Sharpness under the volume criterion.* In fact consider any compactly supported absolutely continuous affine color laws whose normalized lifts have densities at most $M$ relative to spherical area probability. For a proposed apex $p$, project orthogonally onto $(p,1)^perp$. The restriction $L$ of this projection to horizontal vectors is invertible. Since $(x,1)=(p,1)+(x-p,0)$, a point in $p+T_i$ projects into $L T_i$, also after positive normalization. Here $T_i$ are the vertex tangent cones of any one labeled simplex. A uniform sphere point projects to a uniform direction by rotational invariance. Therefore each cone mass is at most $M$ times the angle of $L T_i$. The latter cones belong to one simplex, so Theorem 9 bounds the minimum mass by $M rho_k$. The sampling and separation argument following Lemma 6 gives the same bound up to arbitrarily small additive error for suitable arbitrarily large finite samples. For any fixed measurable selection with a common point, include its masses in the empirical approximation by the law of large numbers and let the errors tend to zero. Thus the bound applies to the law itself as well.

For an explicit common law, condition a uniform sphere point on last coordinate at least $1/d$, then divide by this coordinate to obtain its affine point. The conditioning probability is $1/2-O(1/sqrt(d))$ by the coordinate density, so $M<=3$ for large $d$. The support is compact in the affine chart. By reflection symmetry the spherical second moments are diagonal; the last is at least $1/d$ by conditioning and at most $3/d$ by domination. Each transverse moment is therefore at least $(1-3/d)/k$. Partition the cap into finitely many positive-measure cells of diameter below $d^(-2)$, ignoring null boundaries. For sufficiently large samples every frequency can be made at most twice the cell probability and empirical second moments at least $I/(3d)$, simultaneously with general position and upper error at most $rho_k$. Couple each sampled lift to a uniform point of its cell. The resulting density is at most six. These lists satisfy both coupling conditions above and allow at most $4 rho_k$, which has the claimed exponential base.

= The sharp exponential base for arbitrary colors

*Theorem 2 (sharp form).* Under just the hypotheses of Proposition 2, there are sublists of original weight at least
$ e^(-o(d))/(k! kappa_d) $
in each color whose transversal cones contain a common open ray. The loss is uniform over the lists and their probability weights. Put $nu=10^(-9)/16$. More precisely the numerator may be taken to be $exp(-O(d^(1-nu)))$.

The volume hypothesis of Theorem 2‴ is not needed. The logarithmic error above is smaller than $d/(ln d)^A$ for every fixed $A>0$. There are two issues. A thin hull makes the shift law more expensive, but it also reduces the radial integral. After canceling these volumes we need a determinant comparison with *slightly enlarged* hulls. The second issue is completing a nearly full determinant without the exponential loss of a general mixed-discriminant bound. We use aggregate isotropy to control the missing directions and a coefficient estimate sensitive to the number of rows that must be changed.

== Paying for a thin hull

We first prove an estimate for arbitrary nonzero input rows of norm at most one, with nonsingular transversals. Write $B_2$ for the ambient unit ball. Fix $a=1/8$, $delta=d^(-a)$ and $C=d^4$. Use the cap minimization of Theorem 2‴ with this $C$ and an even moment order $m$ chosen as follows:
$ D=ln(1/delta)=a ln d, quad u_0=10^(-9) D, quad m=d e^(u_0)+O(1), quad h=e^(-2u_0). $
Only evenness and positivity of the order are needed in the cap calculation. Now *absorb* the cap by replacing each row $x$ by $e^(-a_i (x)/m)x$ and using its original probability. This preserves each determinant-weighted summand. Recomputing the seminorms with the new rows and original laws, we have $F_i (x)^m<=C$ on every new row, since its tilted marginal is $p_i (x) F_i (x)^m$.

Compute tensor leverage on these scaled rows under the original probabilities. Declare a row bad if leverage exceeds $C^2 N$ where $N=binom(d+m/2-1,m/2)$ uses the new moment order. Original bad mass is at most $C^(-2)$ per color, tilted bad mass at most $1/C$. Write $K_i$ for the symmetric convex hull of all nonbad scaled rows, including cap-active ones. Thus $K_i$ contains the unchanged original rows except on mass at most $2/C$. Put
$ r_i=(abs(K_i+delta B_2)/kappa_d)^(1/d), quad M=max_(x_i in K_i) abs(det(x_1,dots,x_d)). $
Here and below volume is in the indicated ambient dimension. As in the diffuse proof, the tensor estimate uses the degree $m/2$ monomials: their outer product acquires the factor $e^(-a_i (x))$, so the Gram matrix is unchanged by absorption. We claim retention at least
$ frac(e^(-o(d)),k! kappa_d) frac(M,product_i r_i). $

Indeed rescale all rows in each color by $1/r_i$. The new normalizer to the power $1/m$ is
$ U=Z^(1/m)/(product_i r_i) >= frac(M,(C^2 N)^(d/m) product_i r_i) $
by the same successive leverage estimate, where $Z$ precedes this last rescaling. Write $A_i=K_i/r_i$, and again use $F_i$ for the recomputed seminorms. Their values on corresponding rows are unchanged. We have $delta<=r_i<=1+delta$, so every row now has norm at most $1/delta$. Thicken $A_i$ to $A_i^+=A_i+epsilon_i B_2$, choosing $epsilon_i>0$ so small that $r_i epsilon_i<=delta/2$ and $epsilon_i max_(norm(v)=1)F_i (v)<=C^(1/m)/m$. Thus $F_i<=(1+1/m)C^(1/m)$ on $A_i^+$, even when $K_i$ is singular.

Use the same centered shift body $Q$, volume $V$ and $t=d^(-3)$ as before, but with the new $h$. For fixed other rows $B$, write $E_B$ for the image under $B$ of the coefficient ball of radius $L/sqrt(d)$. The centered convolution and separating-mean argument of Theorem 2‴ with $h A_i^+$ gives a shift law with $z B in h A_i^+$, $norm(EE z)<=t$ and density relative to uniform at most
$ (1+L/(t sqrt(d))) frac(abs(A_i^+ + h^(-1) E_B),abs(A_i^+)) <= H frac(kappa_d,abs(A_i^+)), quad H=e^(o(d)). $
For the last inequality, the squared semiaxes of $(r_i/h)E_B$ sum to at most $4 L^2 h^(-2)delta^(-2)$ by the row norm bound. Drop axes below $delta/4$ and take a $delta/4$-net on the remaining ellipsoid. There are $O(L^2 h^(-2)delta^(-4))$ retained axes, each polynomially bounded, so the logarithm of the net size is $O(d^(4a)e^(4u_0)(ln d)^3)=o(d)$ by a ball covering. This is a $delta/2$-net in the original space. After multiplying by $r_i$ the numerator body is covered by that many translates of $K_i+delta B_2$, proving the bound. Nothing depends on a lower bound on $epsilon_i$.

Draw the full determinant-tilted basis and the conditionally independent shifts. Charge bad basis rows separately, at cost at most $d/C$ in all. Do not exclude a row just because its cap is active. Count lightness before trimming. The projective formulas still hold with $x=t_x (n+w_x B)$, $u_x=1/abs(t_x)$, without using unit length. The own shift gives $v=w_x-z/t_x$ and the direction $theta=(x-z B)/norm(x-z B)$ determines the sign and $v$. The largest-cutoff argument bounds the original mass of contributing light rows by $alpha$ at each direction. Other shifts have integrated out before varying this row.

On a nonbad contributing row, $R=norm(x-z B)<=(1+h)rho_i (theta)$ where $rho_i$ is the radial function of $A_i^+$. The radial Jacobian remains $abs(det(x,B))/R^d$ for nonunit rows: the plane area factor is the volume of the other rows and the normal displacement is $abs(t_x)$. Hence
$ abs(det(x,B))^m dif z=R^(k+m) abs(det(theta,B))^(m-1) dif S(theta). $
After the light-mass bound, Hölder over the other rows gives the factor $U^(m-1) F_i (theta)^(m-1)$. Now
$ rho_i (theta)^(k+m) F_i (theta)^(m-1)<=e C rho_i (theta)^d, quad integral rho_i (theta)^d dif S(theta)=d abs(A_i^+). $
This cancels precisely the volume denominator in the shift density. The probability of a light draw with nonbad own row is therefore at most $alpha d kappa_d H e C (1+h)^(k+m)/(V U)$. Choose $alpha$ to make this $1/(2d)$. The conditional trimming argument is unchanged: shifts have the same coefficient bounds and mean bound, and $u_y/u_x<=1$ for retained replacements. The total failure probability is at most $1/2+d/C+6d^(-6)<1$. Retaining $alpha/2$ and using $V>=e^(-o(d))/k!$, $m h=o(d)$ and $(d/m)ln(C^2 N)=o(d)$ proves the claim. All radial rescalings preserve open cones.

== Extracting a coefficient with a small perturbation

For $d$ rows $y_i$ (possibly zero) and positive semidefinite matrices $G_i$ put
$ p(u,v)=det sum_i (u_i y_i^top y_i+v_i G_i). $
For $0<q<=1$ we have
$ [z_1 dots z_d] p(z,z) >= e^(-q d) inf_(z>0) frac(p(z,q z), product_i z_i). $
The infimum is the capacity of the perturbed polynomial at the all-ones exponent vector. A smaller perturbation on the right buys a smaller loss in coefficient extraction. No minimizer is needed.

*Proof.* The determinant has nonnegative coefficients by expanding the matrices as sums of rank-one matrices and using Cauchy–Binet. It is real stable or zero: with all imaginary parts positive the imaginary part of the matrix is positive definite unless there is a common kernel. Stability means nonvanishing on the product of open upper half-planes. Identification of two variables, differentiation and specialization at real numbers preserve stability up to the zero polynomial. For clarity, the last assertion follows by taking a limit from above and using Hurwitz's theorem on complex lines (a nonzero polynomial vanishing at an interior point has a nonzero restriction along some line through it). For differentiation, the leading coefficient in the differentiated variable is stable by the same limit at imaginary infinity after division by the leading power. Thus the univariate degree does not drop at interior values of the other variables, and Gauss–Lucas applies.

Eliminate one pair by identifying its variables with $s$ and taking the linear coefficient in $s$. The remaining uneliminated rank-one variables still have degree at most one. With other variables fixed positive write the current polynomial as $A_0 (v)+u B_0 (v)$, and denote the coefficients of $1,u,v$ by $a,b,c$. If $a=0$, letting $u$ decrease to zero with $v=q u$ makes the ratio to $u$ tend to $b+q c<=b+c$. Otherwise real-rootedness and nonnegativity give $A_0 (v)<=a exp(c v/a)$ for $v>0$ by factoring into linear terms. Also $B_0/A_0$ is nonincreasing there. Indeed if its derivative were positive at some positive real point, then at a nearby point just above it the ratio would have positive imaginary part. Its negative reciprocal would be a root in the upper half-plane for $u$, impossible. Hence
$ A_0 (v)+u B_0 (v)<=(a+b u) exp(c v/a). $
Take $S=b+c+tau$ with $tau>0$, $u=a/(q S)$ and $v=q u$. Then
$ frac(A_0 (v)+u B_0 (v),u)<= S(q+b/S) e^(c/S)<=S e^q, $
using $q+b/S<=1+q-c/S<=exp(q-c/S)$. Let $tau$ decrease to zero. Thus the coefficient $b+c$ is at least $e^(-q)$ times the infimum of the ratio along this ray. Fix all other pairs at $(z_j,q z_j)$, divide by the remaining monomial and take the infimum. Iteration proves the estimate, including when an intermediate polynomial vanishes. #h(1fr) $square$

*Relation to capacity inequalities.* The same test also gives a split version. Let $alpha_i+beta_i=1$ with both nonnegative. Replace the infimum by $inf_(u,v>0) p(u,v)/(product_i u_i^(alpha_i) v_i^(beta_i))$ and the factor by $exp(-sum_i beta_i (1-ln beta_i))$, with $0 ln 0=0$. Indeed along the ray $v=q u$ the pair monomial is $q^beta u$. At each elimination separately take $q=beta_i$ for $beta_i>0$, or let $q$ decrease to zero for $beta_i=0$.

This split inequality is also a specialization of the stronger bounded-degree pairing bound of Gurvits and Leake \[GL, Definition 4.1 and Theorem 4.4\]. Use integer degree caps $(1,n_i)$ with $n_i>=max(1,op("rank") G_i)$ and pair with $product_i (u_i+n_i v_i)$. The inverse-binomial weights cancel the $n_i$ on the selected terms, giving exactly our coefficient. The test polynomial has split capacity $product_i n_i^(beta_i)/(alpha_i^(alpha_i) beta_i^(beta_i))$ by weighted arithmetic-geometric mean. Their bound replaces $e^(-beta_i)$ in each factor by $(1-beta_i/n_i)^(n_i-beta_i)$, with endpoint values by continuity. We included the direct argument to apply the estimate without optimizing exponents: we use $q=1$ for the fallback and $q=sqrt(gamma)$ for the determinant comparison below.

== Completing a partial determinant

Suppose the original unit rows have aggregate second moment $I_d$, as in Proposition 2. Each symmetric convex hull $K_i subset.eq B_2$ contains unchanged original rows of mass at least $1-2/C$, with $C>=d^4$. Write $B_i$ for the second moments of these rows with their original subprobabilities. Thus $sum_i B_i<=I_d$, $tr B_i<=1$ and $epsilon=d-sum_i tr B_i<=2d/C$. Put
$ R=product_i r_i, quad D=ln(1/delta)=a ln d. $
We will prove $M >= R exp(-O(d^(1-nu)))$.

*Weighted comparison.* For positive weights $z$, let $xi_j$ be the eigenvalues of $B(z)=sum_i z_i B_i$ in *increasing* order. In an orthonormal eigenbasis $v_j$ the entries $W_(j i)=v_j^top B_i v_j$ have row and column sums at most one, with total deficit $epsilon$. Write $z'_i$ for the increasingly ordered weights, relabeling columns accordingly. For the first $l$ rows, their column totals $p_i$ lie in $[0,1]$ and sum to at least $l-epsilon$. Hence, with $c=1-epsilon$,
$ sum_(j<=l) xi_j=sum_i p_i z'_i>=sum_(i<l) z'_i+c z'_l>=c sum_(i<=l) z'_i. $
Indeed one minimizes by filling the cheapest columns first. Thus for concave increasing differentiable functions $f_j$ such that the slopes $f'_j (xi_j)$ are nonincreasing in $j$,
$ sum_j (f_j (xi_j)-f_j (c z'_j))>=sum_j f'_j (xi_j)(xi_j-c z'_j)>=0 $
by summation by parts. All eigenvalues are positive by the first partial sum.

Taking $f_j (x)=ln x$ gives $det B(z)>=c^d product_i z_i$. The coefficient estimate with $y_i=0$, $G_i=B_i$ and $q=1$ gives $M^2>=e^(-d)c^d$: the coefficient is the integral of the squared determinant against the row subprobabilities. Indeed it is multilinear in the matrices, and for a row matrix $X$ we have $det(X^top op("diag")(z) X)=(det X)^2 product_i z_i$.

Write $F=ln R$ and assume $F>=-d$ by the fallback. We will first choose a small number of rows whose removal or projection gives a gain in volume radius. This gain will pay for the exceptional directions in the capacity argument.

*Thin directions.* Put $x=D$, $eta=e^(-x/8)$ and $D_i=K_i+e^(-x) B_2$. For each color maximize $ln det(H_i+eta I_d/d)$ over the convex hull of $y^top y$ for $y in K_i$. Differentiating toward any such point gives
$ y(H_i+eta I_d/d)^(-1)y^top <= tr(H_i(H_i+eta I_d/d)^(-1)) <= d. $
Write $E_i$ for the spectral subspace of $d H_i$ below $eta$ and $P_E$ for orthogonal projection onto a subspace $E$. The projection of $D_i$ onto $E_i$ has radius at most $sqrt(2eta)+e^(-x)<=3 e^(-x/16)$. With $l_i=dim E_i$, slicing gives
$ d ln r_i<=ln frac(kappa_(l_i) kappa_(d-l_i),kappa_d) + l_i ln(3e^(-x/16)) + (d-l_i)ln(1+e^(-x))<=-l_i x/16 +O(d). $
Here the product of two unit balls is in the ball of radius $sqrt(2)$. Thus $sum_i l_i=O(d^2/x)$. Call a color narrow if $l_i>d/16$, and let $m_0$ count these colors. Let $L_0$ be the spectral subspace of $frac(1,d) sum_i P_(E_i)$ for eigenvalues at least $1/8$, with $ell=dim L_0$. Set
$ p=max(m_0,ell)=O(d/x), quad s=10^(-9)x, quad gamma=e^(-s). $

*Forcing rows before symmetrization.* We claim that we can fix rows from distinct colors, with span $V_*$ of dimension $q_0$ equal to their number and parallelotope volume $Delta_0$, so that
$ ln Delta_0 + F_perp >= F+g, quad F_perp= frac(1,d-q_0) sum_(i " remaining") ln frac(abs(P_(V_*^perp) D_i),kappa_(d-q_0)), $
where $g=10^(-7)p x$ if $p>=d gamma$ and $g=0$ otherwise. For $p<d gamma$ the claim is immediate with no rows, $q_0=0$ and $Delta_0=1$. For the rest of the forcing argument suppose $p>=d gamma$ and take $q_0=ceil(p/64)$. We have $q_0=o(d)$ and $ln(d/q_0)<=s+ln 64$.

For any such choice, a fiber parallel to $V_*$ has volume at most $kappa_(q_0)(1+e^(-x))^(q_0)$. Also
$ frac(kappa_(q_0) kappa_(d-q_0),kappa_d)<=(e d/q_0)^(q_0/2) $
by fitting the product of balls of radii $sqrt(q_0/d)$ and $sqrt(1-q_0/d)$ in the unit ball. Hence slicing gives
$ F_perp >= F - frac(d,d-q_0) sum_(i " fixed") ln r_i - frac(q_0,2) ln(d/q_0)-O(q_0). $
Indeed replacing $F$ by $d F/(d-q_0)$ loses at most $O(q_0)$ since $F>=-d$.

If $p=m_0$, choose the fixed colors among the narrow ones. After $j<q_0$ choices, the remaining narrow colors have total second-moment trace outside the span of the chosen rows at least $c(p-j)-j$, since each trace is at least $c$ and their sum of matrices is at most $I_d$. The unchanged subprobabilities on those colors have total mass at most $p-j$, so a remaining original row has residual length at least $1/2$. Choose it and continue. We have $Delta_0>=2^(-q_0)$, while each removed $ln r_i<=-x/256+O(1)$. The gain is at least $q_0(x/256-s/2-O(1))>=g$ for large $x$.

*Simultaneous projections.* Suppose instead $p=ell$. Put $beta=ell/d$. At step $j<q_0$, with current span $V_j$, form
$ E'_i=E_i inter V_j^perp, quad T_i=P_(E'_i)(L_0), quad P=frac(1,d) sum_i P_(T_i). $
Since $dim T_i<=ell$ we have $tr P<=ell$. Moreover $tr(P_(L_0)P)>=ell/8-j$: on $L_0$ the projections onto $T_i$ and $E'_i$ agree, and passing from $E_i$ to $E'_i$ loses at most $j$ dimensions.

Use the sum of the remaining unchanged-row subprobabilities divided by $d$ as a subprobability law for a column $X$. Its second moment is $frac(B_*,d)$, where $0<=B_*<=I_d$ and $tr(I_d-B_*)<=j+epsilon$. Since $P_(L_0) P$ has operator norm at most one, $abs(tr(P_(L_0) P (I_d-B_*)))<=tr(I_d-B_*)$ by diagonalizing the deficit. Thus
$ EE (X^top P_(L_0) P X)=frac(tr(P_(L_0) P B_*),d)>=(ell/8-2j-epsilon)/d>=beta/16. $
Call $i$ good for $X$ when $norm(P_(T_i) X)>=sqrt(beta)/32$. In the average over colors the absolute contribution from bad pairs is at most $beta/32$ by $EE norm(P_(L_0) X)^2<=beta$. If every available row were good for at most a fraction $u$ of the colors, Cauchy–Schwarz would bound the good contribution by
$ sqrt(u EE norm(P_(L_0) X)^2) sqrt(EE frac(1,d) sum_i norm(P_(T_i) X)^2)<=sqrt(u) beta. $
Thus some row is good for at least a fraction $1/1024$ of all colors. Choose it and repeat. Since $T_i subset.eq V_j^perp$, this gives $Delta_0>=(sqrt(beta)/32)^(q_0)$.

Let $a_i$ count the steps at which color $i$ was good. Then $sum_(i " remaining") a_i>=q_0 d/2048$ eventually, since at most $q_0^2$ incidences were removed. Let $u_j$ be the unit vectors from Gram–Schmidt on the chosen rows. At a good step the distance of $P_(E_i)u_j$ from the span of the earlier projected vectors is at least $sqrt(beta)/32$: the subspace $T_i$ annihilates those earlier projections and projection onto it is only increased in norm by the normalization. Consequently the volume of any fiber of $D_i$ parallel to $V_*$ is at most
$ kappa_(q_0-a_i) (1+e^(-x))^(q_0-a_i) kappa_(a_i) (frac(96e^(-x/16),sqrt(beta)))^(a_i). $
Indeed fix the coordinates at nongood steps. The projection of the remaining coordinates into $E_i$ has volume factor at least $(sqrt(beta)/32)^(a_i)$, and the allowed image lies in a ball of radius $3e^(-x/16)$. Integrate over the other coordinates. Since $kappa_(q_0-a_i) kappa_(a_i)<=2^(q_0/2) kappa_(q_0)$, this improves the preceding slicing estimate to
$ ln Delta_0+F_perp-F >= frac(q_0,2048)(x/16-frac(1,2)ln(d/ell)-O(1)) - frac(q_0,2)(ln(d/q_0)+ln(d/ell))-O(q_0). $
Here $ln r_i<=ln(1+e^(-x))$ on removed colors. Since $ln(d/ell)<=s$ and $q_0>=p/64$, the lower bound is at least $q_0 (x/32768-(1+1/4096)s-O(1))>=g$ for large $x$. This proves the claim.

*An almost complete determinant.* Apply the simultaneous Steiner argument for the normalizer of Theorem 2‴ in dimension $d-q_0$ to the remaining projected bodies, scaling them first into the unit ball. Lift these projected choices to the original enlarged bodies $D_i$. Adding components in $V_*$ does not change the determinant because the fixed rows span $V_*$. By orthogonal decomposition the full determinant gains the factor $Delta_0$ from the fixed rows, giving absolute determinant at least $exp(F+g)$ after undoing that scaling. Expand the remaining rows multilinearly. For a term with $t$ ball rows let $Delta$ be the volume of the retained rows including the fixed ones. The term has magnitude at most $e^(-t x) Delta$ by Hadamard after projection. Summing the weights $e^(-t x/2)$ over subsets gives at most $(1+e^(-x/2))^d$. Hence some set $I$ of $d-t$ retained rows $y_i in K_i$ satisfies
$ Delta^2=det((y_i dot y_j)_(i,j in I))>=exp(2F+2g+t x)(1+e^(-x/2))^(-2d). $
Set $y_i=0$ elsewhere.

*Clipped capacity.* Set $Y(z)=sum_i z_i y_i^top y_i$, $H(z)=sum_i z_i H_i$ and
$ A=Y(z)+gamma H(z)+gamma B(z). $
We will lower-bound $frac(det A,product_i z_i)$ for arbitrary positive weights. By common scaling arrange that $w_i=min(z_i,1/gamma)$ sums to $d$ over the non-narrow colors. This is possible by continuity since their number is $d-O(d/x)$. On narrow colors take $w_i=min(z_i,1)$ instead. Thus $sum_i w_i<=2d$, and at most $m_0+gamma d$ weights were clipped.

Fix $0<tau<1$. Let $n$ count the eigenvalues of $A$ below $tau$ and $R_0$ index the $n$ smallest weights $z_i$, breaking ties arbitrarily. For any $J subset.eq I without R_0$ we claim
$ frac(det A,product_i z_i) >= e^(-3gamma d) Delta^2 (gamma c)^n
  (product_(i in J) frac(w_i (1+gamma^2 c z_i),z_i))
  (product_(i in.not (J union R_0)) frac(tau(1+gamma^2 c z_i),z_i)). $

Indeed order eigenvalues decreasingly for this calculation. Use as $a_j$ the eigenvalues of $Y(w)$ through position $abs(J)$ and $tau$ thereafter through $d-n$. Since $A>=Y(w)$, the corresponding eigenvalues of $A$ are at least $max(a_j,gamma xi_j)$, with $xi_j$ the eigenvalues of $B(z)$; the last $n$ are at least $gamma xi_j$. We have $sum a_j<=3d$ and $max(a,b)>=a(1+gamma b)/(1+gamma a)$. Hence
$ det A>=e^(-3gamma d) (product_(j<=d-n) a_j) (product_(j<=d-n)(1+gamma^2 xi_j)) (product_(j>d-n) gamma xi_j). $
For the last two products apply the weighted comparison in increasing order, using $ln(gamma u)$ for the smallest $n$ entries and $ln(1+gamma^2 u)$ thereafter. The slopes are nonincreasing even across the break since $1/u>=gamma^2/(1+gamma^2 u)$. Thus replace the eigenvalues in these products by the ordered weights multiplied by $c$. Keeping only the terms from $J$ in $Y(w)$ bounds the product of its largest $abs(J)$ eigenvalues below by $Delta^2 product_(i in J) w_i$, by the Gram determinant and the fact that deleting rows of norm at most one cannot reduce volume. This proves the claim.

The deletion argument does not require the forced colors to remain in $J$. Each factor indexed by $J$ is at least one for an unclipped weight and at least $gamma^2 c$ otherwise. Their total logarithmic loss is at most $(2s-ln c)(m_0+gamma d)$. We control the other factors by two choices of threshold.

- If at least half the weights are below $e^(-x/4)$, take $tau=e^(-x/5)$. Since $d H_i>=eta(I_d-P_(E_i))$, averaging over non-narrow colors with weights $w_i/d$ gives $A>=gamma eta(I_d-E)$ with $0<=E<=I_d$ and $tr E<=d/16$. As $tau/(gamma eta)$ tends to zero, $n<=d/8$ eventually. Take $J$ to consist of the indices in $I without R_0$ with $z_i>=e^(-x/4)$. At least $d/2-n$ small weights in the final product give a logarithmic gain of at least $x/20$ each, paying for $(gamma c)^n$ since $s=10^(-9)x$.
- Otherwise $U=\{i:z_i>=e^(-x/4)\}$ has at least $d/2$ elements. Take $tau=e^(-x/2)$. Summing the bounds on $H_i$ over $U$ gives
  $ A>=gamma eta e^(-x/4) (I_d/2-frac(1,d) sum_(i in U) P_(E_i)). $
  Thus every unit vector in the spectral subspace of $A$ below $tau$ has quadratic form at least $1/4$ in $frac(1,d)sum_i P_(E_i)$ for large $x$. Its projection onto $L_0$ is nonzero, so $n<=ell$ by injectivity. The factor $(gamma c)^n$ costs at most $(s-ln c)ell$ in the logarithm. Take $J=I without R_0$.

In both cases the remaining unpaid factors in the final product number at most $t$ and are at least $tau gamma^2 c>=e^(-x)$, so the bonus $exp(t x)$ in $Delta^2$ covers them. The remaining losses from clipping and the last $n$ eigenvalues total at most
$ (2s-ln c)(m_0+gamma d)+(s-ln c)ell <= 3s p+O(d e^(-s/2)). $
Here $-ln c=O(d^(-3))$. If $p>=d gamma$, the bonus $2g$ exceeds $3s p$; otherwise $s p<=s d gamma=O(d e^(-s/2))$. Therefore
$ ln frac(det A,product_i z_i)>=2 F-O(d e^(-s/2)). $
Here we used $s gamma+e^(-x/2)=O(e^(-s/2))$.

*Recovering a determinant.* Take $q=sqrt(gamma)$ and $G_i=q(H_i+B_i)$ in the grouped coefficient estimate. The matrix in the capacity is precisely $A$. The coefficient on the left is an integral of a squared determinant: for each row use unit mass at $y_i$, plus $q$ times each measure representing $H_i$ and $B_i$. The resulting measure on $K_i$ has mass at most $1+2q$. Consequently
$ (1+2q)^d M^2>=e^(-q d) exp(2 F-O(d e^(-s/2))). $
Since $q=e^(-s/2)=d^(-nu)$, this proves the claim. #h(1fr) $square$

== Conclusion of the sharp lower bound

Use the compact normalization of Proposition 2. All transversals at the maximizing configuration remain nonsingular, and the aggregate second moment is the identity for the original laws. Recall that $a=1/8$ and $C=d^4$. The retained hulls constructed in the first step satisfy precisely the deletion hypothesis of the determinant comparison. For clarity, the radial argument gives the fraction
$ frac(M,k! kappa_d product_i r_i) frac(b^k,8e^2 d^2 C H (1+h)^(k+m) (C^2 N)^(d/m)), $
using $V>=b^k/(2e k!)$. Here $-k ln b=O(sqrt(d)(ln d)^4)$ by Theorem 2′, $ln H=O(sqrt(d)e^(4u_0)(ln d)^3)$ and hence $ln H<=d^(0.51)$ by the covering estimate, and $(k+m)h=O(d e^(-u_0))$. The binomial estimate $ln N=O(d(1+u_0))$ gives $(d/m)ln(C^2 N)=O(d(1+u_0)e^(-u_0))$. Thus all logarithmic losses fit within $O(d^(1-nu))$ since $u_0=2nu ln d$. The common open ray persists under sufficiently close approximation by a realized normalization, and we undo the invertible map and the positive row rescalings. This proves the sharp form. #h(1fr) $square$

= From cones to closed simplices

*Finite classes.* Give the points of each finite list arbitrary positive weights of sum one. If all transversals are affinely independent, apply whichever of Proposition 2 and Theorem 2′ gives the larger fraction to the lifts $(x,1)$. The common vector is a strictly positive linear combination of the lifts in each retained transversal. Its last coordinate is therefore positive. Divide by that coordinate to obtain $(p,1)$; the coefficients now sum to one and give strictly positive barycentric coordinates for $p$ in every retained simplex. The same proof applies to the fractions of Theorem 2″ and the sharp form of Theorem 2 for sufficiently large dimensions. Uniform weights $1/abs(X_i)$ give the stated size bound without any equality of class sizes.

For arbitrary lists perturb the indexed points by amounts tending to zero so that every transversal becomes affinely independent. This is possible since each forbidden determinant is a nonzero polynomial in the indexed coordinates and there are finitely many. Pass to a subsequence with fixed retained indices. The common points lie in a fixed bounded ball containing all perturbed points, so pass further to a convergent subsequence. Closed simplex containment passes to the limit: for any convergent sequence of vertex tuples and witnesses one can pass to a subsequence of the barycentric coefficients in the compact probability simplex. This yields the required containment for each original retained tuple, but no strictness is asserted in this limit.

*Borel measures.* For each positive integer $j$ choose a Borel map $q_j: RR^k -> RR^k$ of finite range with $q_j(x) -> x$ for all $x$, for example by rounding to mesh $1/j$ inside $[-j,j]^k$ and sending the exterior to zero. Apply the weighted finite result to the image laws of $mu_i$ under $q_j$, omitting zero masses. Write $Y_(i,j)$ for the retained finite sets and $p_j$ for the common point. Thus
$ mu_i(q_j^(-1)(Y_(i,j))) >= alpha_0. $
Use this rounding map. Choose a fixed ball with complement of mass less than $alpha_0$ for each $mu_i$. Its images under all sufficiently late $q_j$ lie in a fixed larger ball. Each $Y_(i,j)$ must meet that larger ball, so the simplex of one such choice per color shows that $p_j$ lies there too.

Pass to a subsequence with $p_j -> p$. By a further diagonal subsequence, for each color and each open ball with rational center and radius the assertion that the ball meets $Y_(i,j)$ is eventually constant. Let $Y_i$ be the closed complement of the union of the basis balls eventually missed by $Y_(i,j)$. If $q_j(x) in Y_(i,j)$ infinitely often along this subsequence, then $x in Y_i$ since $q_j(x) -> x$. Consequently
$ mu_i(Y_i) >= mu_i(limsup_j q_j^(-1)(Y_(i,j))) >= limsup_j mu_i(q_j^(-1)(Y_(i,j))) >= alpha_0. $
Conversely every neighborhood of any $y_i in Y_i$ contains a rational basis ball containing $y_i$ meeting $Y_(i,j)$ for all sufficiently large $j$. Thus we can approximate each chosen $y_i$ by points of $Y_(i,j)$ along the same subsequence for all colors. Passing to the limit in closed simplex containment gives $p in conv\{y_1,dots,y_d\}$ for every such tuple. The argument works unchanged with the fractions of Theorem 2″ and the sharp form of Theorem 2. This finishes the lower bound in Theorem 1. #h(1fr) $square$


= Simultaneous symmetrization

We next bound how much of a sphere can lie in each of several sets if *every* choice from their convex hulls is independent. For a convex body $E$ in $RR^d$, let $h_E(v)=max_(x in E) x dot v$ be its support function and $abs(E)$ its volume. We regard a functional $v$ as a column.

*Lemma 3.* Suppose $E_1,dots,E_d$ are convex bodies in $RR^d$. For every $s in \{plus.minus 1\}^d$ suppose there is a vector $v_s$ strictly in orthant $s$ with
$ h_(E_i)(v_s) <= abs(v_(s,i)) quad (1 <= i <= d). $
Then
$ (product_i abs(E_i))^(1/d) <= frac(2^d,d!). $
Equality holds if each body is the unit ball of the sum norm.

*Proof.* Center all the bodies' fibers parallel to one coordinate axis $j$, keeping their lengths. This Steiner symmetrization preserves volume by integration along the fibers. It preserves convexity because the fiber length is concave on the projection, and preserves all previously obtained symmetries under reflection of other coordinates.

Pair the witnesses that differ only in sign $j$, moving that coordinate to the end for notation. Normalize by positive multiples to write the pair as $(a,1)$ and $(b,-1)$. Replace it by $((a+b)/2,plus.minus 1)$. The two new vectors still have the prescribed signs. Indeed the signs of $a$ and $b$ agree coordinate by coordinate.

For a nonempty fiber $[l,r]$ of $E_i$ above $z$, the two original support inequalities give
$ a dot z + r <= A_i, quad b dot z - l <= B_i, $
where $A_j=B_j=1$ and otherwise $A_i=abs(a_i)$, $B_i=abs(b_i)$. Averaging gives
$ (a+b)/2 dot z+(r-l)/2 <= (A_i+B_i)/2. $
The right side is the absolute value of coordinate $i$ of either new witness. The left side is the maximum on the centered fiber for either witness. This establishes the hypothesis again for all bodies at once.

After all $d$ operations, every body is invariant under all coordinate reflections. Take the surviving positive witness $v$. The final body of index $i$ lies in $sum_j v_j abs(x_j)<=v_i$, a union of $2^d$ reflected simplices of disjoint interiors. Therefore
$ abs(E_i) <= frac(2^d v_i^d,d! product_j v_j). $
Multiplication cancels the witness coordinates. The equality example uses $v_s=s$. #h(1fr) $square$

= Independent choices on the sphere

Use normalized surface measure on the unit sphere in $RR^d$. Call sets $A_1,dots,A_d$ *separated* if no linear hyperplane meets all their convex hulls. Equivalently, every choice of one vector from each convex hull is independent. This is a condition on entire convex hulls, not just on choices of original points.

*Proposition 4.* For separated measurable sets of spherical masses $p_i$,
$ (product_i p_i)^(1/d) <= frac(2^d,b_d d! kappa_d), quad b_d=frac(binom(2d,d),binom(3d,d)) >= (16/27)^d. $
The elementary bound with $b_d=2^(-d)$ in the denominator follows without any estimate on symmetry from the literature.

*Proof.* We may assume all masses are positive and, by inner regularity and approximation from within, that the sets are compact. For each sign pattern $s$, zero is outside the convex hull of the union of the sets $s_i A_i$: otherwise grouping a convex combination by color gives a nontrivial linear dependence, filling any unused colors arbitrarily. Thus strict separation supplies a column $w_s$ with $s_i x w_s>0$ on each $A_i$.

Let $C_i$ be the cone generated by $A_i$ intersected with the closed unit ball. The all-positive witness bounds the norms of points of $conv A_i$ away from zero, so the cone is closed. Every nonzero point in it is a positive multiple of a hull point. By radial integration $abs(C_i)>=kappa_d p_i$. In particular these are full-dimensional convex bodies.

Choose $u_i$ such that the symmetric set
$ F_i=(C_i-u_i) inter (u_i-C_i) $
has volume at least $b_d abs(C_i)$. This is the symmetry bound of Fu and Li \[FL, Corollary 3.7\]. The supremum in their definition is attained: $z mapsto abs(C inter (z-C))$ is continuous and supported on the compact set $C+C$. Take $u=z/2$. For the elementary version, for any convex body $C$ the substitution $(u,z) mapsto (u+z,u-z)$ yields
$ integral_C abs((C-u) inter (u-C)) dif u=2^(-d) abs(C)^2, $
since both endpoints in $C$ imply that their midpoint belongs to $C$. Averaging suffices.

Positive volume of $F_i$ puts $u_i$ in the interior of $C_i$, so in particular it is nonzero. The matrix $U$ with these rows has $0<abs(det U)<=1$ by separation and Hadamard's inequality. Set $E_i=F_i U^(-1)$ and $v_s=U w_s$. For $z in F_i$ both $u_i plus.minus z$ belong to $C_i$, so $abs(z w_s)<=abs(u_i w_s)$. Consequently $v_s$ has the required strict signs and $h_(E_i)(v_s)<=abs(v_(s,i))$. Lemma 3 applies. Since $abs(E_i)=abs(F_i)/abs(det U)>=b_d kappa_d p_i$, the assertion follows. #h(1fr) $square$

= The finite obstruction

*Orientation.* Consider finite classes in joint affine general position in $RR^k$, with all indexed points distinct. Suppose each selected class has at least two points and the rainbow simplices of the selection have a common point $p$. All their oriented determinants, with colors in a fixed order and a final coordinate one, have the same strict sign.

Indeed, if replacing one apex changes sign, the two apexes are on opposite sides of the affine hyperplane $H$ of the common facet. Then $p$ lies on that facet. Take a facet vertex $x$ with strictly positive barycentric coefficient there and replace it by another selected point $x'$ of its color. General position puts $x'$ off $H$. Choose the apex on the same side of $H$ as $x'$. The new simplex meets $H$ only in the hull of the unchanged facet vertices, which excludes $p$ (the hull is empty if $k=1$). This is impossible. Any two transversals are connected by single replacements.

Normalize the lifts to unit length. Multilinearity expresses a determinant of arbitrary convex combinations within the colors as a convex combination of the strict same-sign determinants. Thus the normalized sets are separated. See also \[BV\] for the relation between orientations and hyperplane transversals.

*Transfer.* Choose $n$ points of each color on the open upper hemisphere and divide by the last coordinate to obtain affine points. For fixed $d$ we may arrange joint general position and an error at most $epsilon$ in each color's empirical measure, relative to uniform hemisphere measure, simultaneously for all intersections of at most $2^d$ open homogeneous hemispheres. Here $epsilon>0$ is arbitrary and $n$ sufficiently large.

For completeness, partition the upper hemisphere into finitely many measurable cells of diameter at most $rho$. A cell meeting both a region and its complement lies within distance in scalar product at most $rho$ of one of the defining equators, using unit normals. By rotation invariance the full-sphere measure of each such band tends uniformly to zero with $rho$; conditioning on the upper half costs at most a factor two. Choose $rho$ so the union costs less than $epsilon/2$. Independent uniform samples have the sum of absolute cell-frequency errors below $epsilon/2$ for all colors with probability tending to one, and joint general position almost surely. Comparing the unions of contained and intersected cells proves the assertion.

For any selection as above take the strict witnesses $w_s$ from Proposition 4 and enlarge each selected spherical set to
$ R_i=inter.big_s \{x in S^(d-1): s_i x w_s > 0\}. $
The enlarged sets are still separated: in any proposed nontrivial dependence of hull representatives, choose the witness whose signs match the nonzero coefficients. Applying it gives a strictly positive sum instead of zero. For a guaranteed fraction $c>0$, take $n$ large enough that $c n>=2$. Each $R_i$ has upper-hemisphere probability at least $c-epsilon$, hence full-sphere mass at least $(c-epsilon)/2$. Proposition 4 and passage to the limit give
$ c_k <= frac(2^(d+1),b_d d! kappa_d) <= frac(2 (27/8)^d,d! kappa_d). $
Stirling's formula gives the coarse bound $c_k<=k^(-k/2) exp(O(k))$. The sharp upper exponential base will follow from Theorem 7. #h(1fr) $square$

= A consequence for simplex angles

*Corollary 5.* For a nondegenerate $d$-simplex, write $omega_i$ for the solid angle at vertex $i$, as a fraction of the whole sphere in $RR^d$. Then
$ (product_(i=0)^d omega_i)^(1/(d+1)) <= frac(2^d,b_d d! kappa_d) = d^(-d/2) exp(O(d)). $
In particular this bounds the smallest angle. Compare \[KKPPT, Theorem 6\]. The sharp comparison follows in Theorem 9.

*Proof.* Omit any one vertex. At each remaining vertex take the open tangent cone intersected with the sphere. Removing the boundary costs zero spherical mass. To see separation, represent a direction by the differentials of its $d+1$ affine barycentric coordinates. They sum to zero and the representation is injective. For a direction in the cone at vertex $i$, all entries except $i$ are strictly positive and coordinate $i$ is strictly negative. These signs persist under convex combinations. Put any such representatives in columns and delete the row for the omitted vertex. Each column is now strictly diagonally dominant, since the deleted entry was positive. The resulting matrix is nonsingular. Apply Proposition 4 to these $d$ sets and multiply over the $d+1$ choices of omitted vertex. #h(1fr) $square$

= Translated tangent cones and directed trees

There is a sharper bound when the sets come from the vertices of one simplex. The translation in the next lemma must be common to all the cones. It need not be the center of the body.

*Lemma 6.* Let $x_1,dots,x_d$ be affinely independent in $RR^k$, with $d=k+1$, and put
$ T_i=\{sum_(j!=i) t_j (x_j-x_i): t_j>=0\}. $
For any convex body $B$ in $RR^k$ and any $p in RR^k$, put $V_i=abs(B inter (p+T_i))$. Then
$ (product_i V_i)^(1/d) <= (k/d)^k max_(z_1,dots,z_d in B) abs(conv\{z_i\}_(i=1)^d). $

*Proof.* Suppose all volumes are positive. For each $i$ maximize $product_(j!=i) t_j$ on the compact convex coefficient domain
$ D_i=\{t>=0:p+sum_(j!=i) t_j(x_j-x_i) in B\}. $
It has positive volume, so the maximizing coordinates $t_(i j)$ are positive. Differentiating the log product along segments to any other point $t in D_i$ gives $sum_(j!=i) t_j/t_(i j)<=k$. Write $D=k! abs(conv\{x_i\}_(i=1)^d)$ for the common absolute Jacobian. The enclosing coordinate simplex gives
$ V_i <= D frac(k^k,k!) product_(j!=i) t_(i j). $

Use the maximizers themselves as points $z_i=p+sum_(j!=i) t_(i j)(x_j-x_i)$ in $B$. Then
$ k! abs(conv\{z_i\}_(i=1)^d) = D sum_(cal(T)) product_((i,j) in cal(T)) t_(i j), $
where the sum runs over rooted trees on the $d$ labels, with each edge pointing toward the root. Indeed subtract $p$ from each point, append a final column of ones and expand along it. For a root $r$ chosen by that expansion, multilinearity chooses one outgoing edge from every other vertex. A directed cycle makes the rows dependent by telescoping. Otherwise the edges form a tree to $r$. In the basis of rows $x_i-x_r$ for $i!=r$, these differences have determinant $(-1)^k$ by ordering children before parents. Hence each nonzero contribution has the same sign: with the cofactor sign restored, the reference determinant is the original augmented determinant, independently of $r$.

By the Prüfer correspondence there are $d^(d-2)$ unrooted trees (successively record the neighbor of the smallest leaf, deleting that leaf until two vertices remain; reconstruct by deleting the smallest available label absent from the remaining sequence). Choosing the root gives $d^k$ trees. Each directed edge occurs in the same fraction $k/(d(d-1))=1/d$ of them. The arithmetic-geometric mean inequality now yields
$ k! abs(conv\{z_i\}_(i=1)^d) >= D d^k (product_(i!=j) t_(i j))^(1/d). $
Comparing with the geometric mean of the bounds on $V_i$ proves the lemma. #h(1fr) $square$

*Theorem 7.* Write $rho_k$ for the normalized angle at any vertex of a regular $k$-simplex and $omega_i$ for the vertex angles of an arbitrary nondegenerate $k$-simplex. Then
$ max\{c_k,(product_i omega_i)^(1/d)\} <= U_k := frac(sqrt(d),k! kappa_k) (k/d)^(k/2) < sqrt(e) rho_k. $
This gives a direct estimate within a constant factor of the regular angle. We will remove that loss by integrating over the sections that occur in the proof of Lemma 6. The asymptotic for the regular angle itself is classical; see Rogers' estimate quoted after \[KKPPT, Question 7\].

*Angles.* For $z_i$ in the unit ball let $Z$ have rows $z_i-bar(z)$, where $bar(z)$ is the centroid. Appending the column of ones and taking the Gram determinant gives
$ (k! abs(conv\{z_i\}_(i=1)^d))^2=d det(Z^top Z) <= d (d/k)^k, $
since $tr(Z^top Z)<=d$. Apply Lemma 6 with $p=0$ and divide by $kappa_k$.

For comparison take the regular simplex with vertices the coordinate vectors of $RR^d$ in their affine span. The $k$ edges out of one vertex have Gram matrix equal to the identity plus the all-ones matrix, with determinant $d$. For a uniform $R$ on the probability simplex of $k$ coordinates, the squared norm of the edge combination with coefficients $R$ is $1+sum_j R_j^2$. In the nonnegative coefficient orthant, the volume up to coefficient sum $s$ is $s^k/k!$, and the relative coefficients on a slice are uniform by scaling. Integrating to the unit-ball boundary therefore gives
$ rho_k=frac(sqrt(d),k! kappa_k) EE (1+sum_j R_j^2)^(-k/2). $
Here $EE sum_j R_j^2=2/d$: each coordinate has tail $(1-t)^(k-1)$ for $0<t<1$, by simplex scaling. Jensen gives
$ U_k/rho_k <= (1+(k-1)/d^2)^(k/2)<sqrt(e). $

*Selection.* We give a proof requiring neither general position nor deletion of boundary points. Compare the corner-region argument of \[KKPPT, Lemmas 13 and 15\]. Write $B$ for the unit ball. For any $epsilon>0$ there is a nonempty finite sample $X subset.eq B$ such that simultaneously for every $Y subset.eq X$,
$ abs(conv Y) >= (frac(\# Y,\# X)-epsilon) kappa_k. $
Here $\#$ denotes cardinality and the outer bars denote volume.

To see this, a $delta$-neighborhood inside $B$ of any compact convex $K subset.eq B$ adds volume tending uniformly to zero. For each point $y$ in this neighborhood but outside $K$ take a unit supporting normal $v$ strictly separating $y$ from $K$, and a unit vector $w$ in a fixed finite net with $v dot w>1/2$. Then $y+3j delta w$ is outside the neighborhood for every positive integer $j$. For each fixed $w$, the set of neighborhood points with this last-visit property is measurable (only finitely many shifts need be tested). Its first $m$ translates by $3 delta w$ are disjoint and lie in $2B$ if $3m delta<=1$. Thus the excess is at most the net size times $abs(2B)/m$. First take $m$ large, then $delta$ small. Partition $B$ into finitely many measurable cells of diameter at most $delta$, and in each cell of volume $v$ take $floor(M v)$ distinct points. Each positive-volume cell allows this. As $M$ grows, the total rounding discrepancy divided by $M$ tends to zero. The cells touched by $Y$ lie in the neighborhood of $conv Y$, and their volume is at least $\#Y/M$. This proves the sampling claim.

Use this same sample for all colors. For a guaranteed fraction $c>epsilon$ and a selection with common point $p$, every selected hull $K_i$ has positive volume and therefore nonempty interior. Translate by $-p$. For each linear functional $f$, some whole $K_i$ lies in $f>=0$; otherwise choosing a negative selected point of each color contradicts the common point. In particular for nonzero $f$ every choice of interior representatives has both a strictly positive and a strictly negative value.

For each $i$, zero is not interior to the convex hull of the other colors. Indeed, choose interior representatives $y_j$. Otherwise $-t sum_(j!=i)y_j$ belongs to that hull for some $t>0$. Write it as a convex combination and group terms by color. Adding $t y_j$ to each group gives $k$ vectors summing to zero, so a nonzero functional vanishes on all of them. Orient it to be nonpositive on $y_i$. It must be nonnegative on some entire other color, hence strictly positive on its interior representative. Its corresponding group cannot vanish under this functional, a contradiction.

Weak separation now gives a nonzero $f_i$ nonnegative on every $K_j$ with $j!=i$, hence positive at every such $y_j$. Every nontrivial dependence among the $d$ forms has coefficients of one strict sign. Indeed, orient it to have a positive coefficient and equate its positive and negative parts. If any coefficient is nonpositive, the positive part is nonzero by evaluation at that color's representative. But the common form is nonnegative at *every* representative: use the part omitting its color. This contradicts the two signs. Thus every $k$ forms are independent, and rescaling by a positive dependence gives $sum_i a_i=0$.

Consequently $x mapsto (a_i(x))_i$ is a linear isomorphism onto the coordinate-sum-zero space. Each class $i$ maps into the cone of vectors with nonnegative coordinates outside $i$. These are exactly the tangent cones generated by $e_j-e_i$ for $j!=i$. Pull back the centered coordinate simplex under this isomorphism and restore the translation. Each selected hull therefore lies in $p+T_i$ for a single simplex. Their normalized volumes in the original ball are at least $c-epsilon$. Lemma 6 and the same ball estimate bound their geometric mean by $U_k$. Let $epsilon$ tend to zero. #h(1fr) $square$

By Stirling, $sqrt(k) U_k^(1/k)->sqrt(e/(2pi))$. Together with the sharp lower bound this proves the limit in Theorem 1. In fact $1/(k! kappa_d)$ and $U_k$ differ by a bounded factor, so
$ ln c_k=frac(k,2) ln frac(e,2pi k) + O(k^(1-nu)), quad nu=10^(-9)/16. $
The same rate holds for the worst case over arbitrary Borel probability laws: equal-weight finite lists are a special case. The exact upper comparison with $rho_k$ is proved in Theorem 10.

*A formulation for arbitrary color laws.* In fact, with $T_i$ the labeled tangent cones of a single nondegenerate auxiliary simplex as in Lemma 6,
$ c_k=inf_(mu_1,dots,mu_d) sup_(p,x_1,dots,x_d) min_i mu_i(p+T_i), $
where the infimum is over compactly supported absolutely continuous probability laws, not necessarily equal. For the lower bound on the right, use the same finite partition argument in a ball containing the supports, rounding $M$ times each cell probability down to an integer. Absolute continuity makes the mass of the excess uniformly small because its volume is uniformly small. Take the same sample size for all colors by dropping at most the number of cells per color: the total rounding and trimming error tends to zero. Every selected hull with mass at least $c-epsilon>0$ has positive volume. The separation argument above encloses these hulls in one translated family, giving any guaranteed fraction up to $epsilon$.

For the converse, smooth each point of each given class into a small uniform ball, retaining its index and giving the ball mass $1/n$ in the mixture. Take any positive fraction strictly below the right side and choose a family of translated cones attaining at least this fraction for each mixture. For each color at least that fraction of its indexed balls meet the interior of its cone, since boundaries are null. Choose one representative in each such intersection. Every rainbow tuple of representatives contains the apex in its hull. Indeed, in the coordinate-sum-zero model of the preceding paragraph their direction columns from the apex sum to zero within each column and are strictly positive off the diagonal. Adding a sufficiently small positive multiple of this matrix to the identity gives a positive column-stochastic matrix. A stationary probability column provides the barycentric coefficients. As the radii tend to zero, fix the retained indices on a subsequence and pass to a limit of the bounded apexes as in the finite transfer. This proves the reverse inequality.

= Regular simplices and polarity

For a full-dimensional simplicial cone $C$ in $RR^k$ let $omega(C)$ denote its normalized solid angle. Write $C^* = \{y: y dot x >= 0 " for all " x in C\}$ for its positive dual. Using the opposite polar convention only reflects the spherical set. In this section $k>=2$, $m=k-1$. We first prove a comparison at a *fixed dual angle*, not just a bound for the product of two angles.

*Theorem 8.* Among simplicial cones with prescribed dual solid angle, the solid angle is maximized by the regular spherical simplex, uniquely up to orthogonal transformations. This is Conjecture 2.2 of Akopyan and Karasev \[AK\]. Compare the product inequality $omega(C) omega(C^*)<=4^(-k)$ in \[F\]. A different constraint appears in \[JLTW, Corollaries 4.7–4.8\]: a prescribed inball for spherical volume, or a prescribed containing ball for spherical mean width.

*Centering a section.* Write the generating vectors as $v_1,dots,v_k$. As in Lemma 6 maximize $product_j t_j$ with $t>=0$ and $norm(sum_j t_j v_j)<=1$. At a maximizer the coordinates are positive and $z=sum_j t_j v_j$ is a unit vector. Differentiating the log product, with a simultaneous normalization back to unit length, gives
$ 1/t_j=k z dot v_j. $
In particular $z$ is interior to both $C$ and $C^*$. The section at $z dot x=1$ is $z+K$, where $K subset z^perp$ has vertices $k t_j v_j-z$ and centroid zero. The corresponding section of $C^*$ is $z-K^∘$, where $K^∘=\{y in z^perp: y dot x <= 1 " for all " x in K\}$. This follows by pairing $z+y$ with every $z+x$ of the first section. The volume product $abs(K) abs(K^∘)$ depends only on $m$: any two simplices with centroid zero differ by an invertible linear map, whose inverse transpose acts on their polars.

With Lebesgue measure on $z^perp$ the angle formula is
$ omega(C) = frac(1,k kappa_k) integral_K (1+norm(x)^2)^(-k/2) dif x. $
Indeed the coordinates $r(z+x)$ have volume element $r^(k-1) dif r dif x$, and the unit ball cuts them off at $r=(1+norm(x)^2)^(-1/2)$. The same formula holds for $-K^∘$ and $C^*$.

*Radial maximization.* The following inequality also follows by integrating the ball-intersection result of Fejes Tóth \[BDY, §1.5\] over the level sets of the density. We give the argument including strictness. Among $m$-simplices of fixed positive volume the displayed integral is largest at the centered regular simplex. For existence, the density is integrable on $RR^m$, and a maximizing sequence captures a positive amount of volume in a fixed ball. Its diameters are bounded: if a simplex has projection length $L$ along a diameter, any perpendicular section of area $A$ gives two pyramids in the simplex with total volume $A L/m$, using the endpoints. The volume inside a fixed ball of radius $R$ is therefore at most $2 R m$ times the simplex volume divided by $L$. Thus all the vertices are bounded, and a convergent subsequence gives a maximizer by continuity (use affine coordinates on a reference simplex).

Center its fibers parallel to any edge on the perpendicular hyperplane through zero. This preserves the simplex class. In projection the two endpoints coincide, and the remaining vertices together with that projection form a simplex of dimension $m-1$. The fiber length is the original edge length times the barycentric coordinate of the coincident projection. Hence the new simplex has as vertices the other projected vertices and the two endpoints of the centered edge. The integral increases strictly unless the original fibers are already centered almost everywhere, by strict radial decrease along each half-line perpendicular to the hyperplane. The fiber midpoints depend affinely on the projected point, so equality means reflection symmetry interchanging the two endpoints and fixing every other vertex. This holds for every edge at a maximizer. All vertex permutations are therefore induced by isometries, and the centroid is perpendicular to every edge. This proves regularity and centering, also for an interval.

*Polar transfer.* Replace $K$ by a centered regular simplex $K_0$ of the same volume. Its negative polar is regular and has the same volume as $-K^∘$. Thus *both* angles weakly increase under this replacement. Dilating $K_0$ continuously increases its angle strictly from zero to $1/2$ and decreases its dual angle strictly from $1/2$ to zero, by the integral formula. We may therefore enlarge $K_0$ until the original dual angle is restored, only increasing the primal angle further. Equality requires the original $K$ to be centered regular. The vectors $z+x$ at the vertices of a centered regular section have equal lengths and pairwise inner products independent of the pair, so they indeed give a regular spherical simplex. #h(1fr) $square$

= The geometric mean of the vertex angles

*Theorem 9.* For every nondegenerate $k$-simplex,
$ (product_(i=1)^d omega_i)^(1/d) <= rho_k, quad d=k+1, $
with equality exactly for regular simplices. In particular some angle is at most $rho_k$, answering \[KKPPT, Question 7\], restated in \[AK, Conjecture 2.1\]. For $k=1$ both angles are $1/2$. For the minimum alone, use the reduction of \[AK\] from Theorem 8: the dual vertex cones cover space with disjoint interiors, by minimizing linear functionals on the simplex, so some dual has angle at least $1/d$, the regular value.

*Dilation lemma.* For a centered regular $m$-simplex $K_m$ of inradius one and $a>m/2$, put
$ F_(m,a)(t)=integral_(e^t K_m) (1+norm(x)^2)^(-a) dif x. $
This function is increasing and log-concave on the whole real line for $m>=1$. Take $F_(0,a)=1$ and argue by induction. At radius $r=e^t$ each facet moves at normal speed $r$ in the parameter $t$. It is centered at the foot of its normal from the origin. Its translate to the parallel linear space is a regular simplex of scale $c_m r$ relative to $K_(m-1)$, for a fixed $c_m>0$ (take $c_1=1$ for point facets). Integrating on facets gives
$ F'_(m,a)(t)=(m+1) r (1+r^2)^((m-1)/2-a) F_(m-1,a)(t-1/2 ln(1+r^2)+ln c_m). $
Indeed partition into pyramids from zero to facets and integrate over parallel slices at distances from zero to $r$. Differentiation takes the endpoint slice times $r$, and rescaling its transverse coordinates by $sqrt(1+r^2)$ gives the formula. The argument of the last factor is concave in $t$, and the power of $1+r^2$ is negative. Thus the derivative is positive and log-concave by induction. Its integral from $-infinity$ to $t$ is log-concave too: for positive log-concave $g$, the ratio $g(t-u)/g(t)$ is nondecreasing in $t$ for every $u>=0$. Integrating in $u$ shows that the logarithmic derivative of the cumulative integral is nonincreasing.

The dilation lemma also follows from earlier log-Brunn–Minkowski theory. For $G(t)=integral_(e^t K_m) exp(-norm(x)^2) dif x$, log-concavity follows from \[BK, Theorem 4\] applied to homothetic copies: the edge transpositions give reflections with common fixed space zero, and logarithmic interpolation of the supports gives the intermediate dilate. Gamma integration and rescaling give
$ F_(m,a)(t)=frac(1,Gamma(a)) integral_RR exp((a-m/2)u-e^u) G(t+u/2) dif u, $
so Prékopa's marginal theorem \[Pr\] applies. The facet argument above avoids this machinery.

*Product of sections.* Now take the actual edge vectors $x_j-x_i$ at each vertex $i$ and the maximizing coefficients $t_(i j)$ of Lemma 6 with $p=0$ and $B$ the unit ball. They give exactly the centered sections $K_i'$ of Theorem 8. The pyramid from zero to $z_i+K_i'$ has height one. Its volume is both $abs(K_i')/k$ and $D k^k product_(j!=i)t_(i j)/k!$, by the determinant of its generating vectors. Thus the tree calculation in Lemma 6 bounds the geometric mean of these *pyramid* volumes, before any loss from enclosing the ball sectors, by
$ (k/d)^k frac(sqrt(d),k!) (d/k)^(k/2). $
For a regular simplex all coefficients are equal by symmetry and uniqueness of the log maximizers. The points $z_i$ form a regular simplex on the unit sphere, so the tree arithmetic-geometric mean bound and the ball determinant bound are equalities. The geometric mean of the section volumes is therefore at most the common regular section volume.

Write $abs(K_i')=e^(m s_i) abs(K_m)$ and define $s_*$ likewise for a section of the regular example. We have $sum_i s_i/d<=s_*$. Apply radial maximization, then the dilation lemma at $a=k/2$:
$ (product_i omega_i)^(1/d) <= frac((product_i F_(m,a)(s_i))^(1/d), k kappa_k) <= frac(F_(m,a)(s_*), k kappa_k)=rho_k. $
For equality the tree bound must be sharp since the radial mass is strictly increasing. All directed rooted trees then have equal products. Comparing stars centered at $j$ with the same trees after changing the parent of $i!=j$ to any $l$ distinct from $i,j$ shows $t_(i j)=t_(i l)$. Comparing roots now shows that these common outgoing values are equal at all vertices. Consequently $z_i$ is a common nonzero multiple of $x_i-bar(x)$, and equality in the inscribed volume bound forces the $z_i$ to be regular: their centroid is zero and their scatter matrix is scalar, so their Gram matrix is a scalar multiple of orthogonal projection off the all-ones vector. This proves the equality claim. #h(1fr) $square$

= Retaining the exact bound under translation

*Theorem 10.* In Lemma 6 take $B$ to be the Euclidean unit ball. For any common translation $p$,
$ (product_i V_i)^(1/d) <= kappa_k rho_k, $
with equality precisely for $p=0$ and a regular simplex. In particular the selection argument in Theorem 7 gives $c_k<=rho_k$. This is an upper bound on the selection constant, not an assertion that this fraction can always be retained.

For $k=1$ use the two complementary intervals. Suppose $k>=2$ and every $V_i>0$. Keep $m=k-1$. The points $z_i$ of Lemma 6 lie on the unit sphere, since otherwise one could increase a coefficient. Moreover $p$ is interior to their simplex. For any nonzero linear functional, choose a vertex $x_i$ minimizing it. The increment $z_i-p$ is a strictly positive combination of the edges out of this vertex and hence has strictly positive functional value. A maximizing vertex gives a strictly negative value. Thus $norm(p)<1$.

*Heights and sections.* Write $h_i=1-p dot z_i>0$. The multiplier equation at the maximum of the log product gives
$ z_i dot (x_j-x_i)=frac(h_i,k t_(i j)). $
Indeed the gradient of the sphere constraint is nonzero since the edge vectors span, and multiplying each equation by its coefficient and summing determines the multiplier. The tangent section at $z_i$ therefore has vertices $p+k t_(i j)(x_j-x_i)$, $j!=i$. Denote its $m$-volume by $A_i$. Its pyramid with apex $p$ has volume $A_i h_i/k$. Let $K=e^(s_*) K_m$ be the centered regular transverse simplex from Theorem 9 for the regular example; put $A_0=abs(K)$. Thus $A_0/k=kappa_k U_k$. Let $delta$ be the volume of the contact simplex with vertices $z_i$ divided by the maximal simplex volume in the ball. Keeping the actual determinant in Lemma 6 gives
$ (product_i frac(A_i h_i,A_0))^(1/d) <= delta. $

*An envelope from sections.* Let $B_m$ be the unit ball in $RR^m$. For positive $A,h$ define
$ F(A,h) = integral_0^min(h,2) abs((1-y/h) (A/A_0)^(1/m) K inter sqrt(y(2-y)) B_m) dif y. $
At inward distance $y$ from the supporting plane the actual section is a translate of the tangent simplex scaled by $1-y/h_i$, until one reaches the apex. Beyond that it is empty. Its intersection with a ball of the specified radius is bounded by that of the centered regular simplex of the same volume. This Euclidean fact is recorded by Fejes Tóth in \[BDY, §1.5\]. Indeed edge symmetrization as in Theorem 8 cannot decrease the intersection. Among simplices of the given volume attaining at least the original intersection, minimize the sum of squared vertex norms. Bounded sublevel sets are compact and volume and intersection vary continuously. Each edge symmetrization decreases the sum strictly unless the midpoint and all other vertices lie in the symmetry plane. Hence a minimizer is centered regular. Consequently $V_i<=F(A_i,h_i)$ and $F(A_0,1)=kappa_k rho_k$.

*Joint concavity in logarithmic coordinates.* The function $F(e^a,e^b)$ is log-concave in $(a,b)$. Subdivide $K$ into congruent simplices along flags of face centers, by joining the center to each facet and repeating inside the facets. On one such piece the successive increments from center to facet center and down to a vertex are perpendicular, since the increment into a face is normal to that face within its parent. Write their lengths as $c_1,dots,c_m$. In these orthogonal axes the piece has coordinates $c_j l_j$ with $1>=l_1>=dots>=l_m>=0$: its vertices are exactly the successive partial sums of the increments.

In the scaled piece use coordinates $c_j e^(s_j)$ and set $y=e^q$. Up to measure-zero boundaries the domain of integration is
$ s_m<=dots<=s_1, quad e^(s_1-(a-ln A_0)/m)+e^(q-b)<=1, quad sum_j c_j^2 e^(2s_j-q)+e^q<=2. $
This domain is convex jointly in all variables, and the density is a constant times $exp(q+sum_j s_j)$. The marginal theorem of Prékopa \[Pr, Theorem 6\] proves the claim upon integrating out $s,q$. All pieces give equal contributions by symmetry.

*The supporting powers.* Put $X=ln(A h/A_0)$ and $Y=ln h$. Let $alpha,beta$ be the two partial derivatives of $ln F$ in $X,Y$ at zero. We will see that
$ F(A,h)<=F(A_0,1)(A h/A_0)^alpha h^beta, quad alpha>0, quad 0<r:=beta/alpha<1/2. $
The inequality follows from the preceding concavity once the derivatives are known. To compute them, take $w$ uniform in $K$, $b=norm(w)^2$ and $s=(1+b)^(-1/2)$. Near the reference parameters the centered comparison pyramid has its apex inside the ball, at axial coordinate $1-e^Y$. A ray from there to the section point with transverse coordinate $e^((X-Y)/m)w$ exits at fraction $L$ satisfying
$ (1-e^Y+e^Y L)^2+e^(2(X-Y)/m)L^2 b=1. $
The positive root is at most one. Integrating along the rays gives $F=A_0 e^X EE[L^k]/k$. At zero parameters $L=s$ and the derivative of the left side with respect to $L$ is $2/s$, uniformly positive. Compactness permits differentiation under the integral. With $EE_*$ the expectation reweighted proportionally to $s^k$, implicit differentiation gives
$ 1-alpha=k/m EE_*(1-s^2), quad beta=k EE_* (s(1-s)+(1-s^2)/m) <= (1+m/2)(1-alpha). $
In the regular coordinate simplex the vertices of $K$ are $sqrt(k/d)(e_j-e_i)-z_i$, of squared norm $2k/d-1=m/d$. Uniform barycentric coefficients have expected sum of squares $2/(m+2)$ as in Theorem 7. The inner product of two distinct vertices is $-1/d$, so $EE b=m/d^2$. Since the reweighting decreases in $b$ while $b/(1+b)$ is increasing and concave, negative covariance and Jensen give
$ 0<1-alpha<=k/(d^2+m)=1/(k+3). $
This proves the asserted range of $r$ since $beta>0$ and $r<=(k+1)/(2(k+2))$.

*The cost of translation.* Write $u_i=p dot z_i$. The matrix with rows $d^(-1/2)(sqrt(k) z_i,1+r u_i)$ has absolute determinant $delta$: the added last-column term is a linear combination of the other columns, and the normalization divides by the regular determinant. Hadamard gives
$ 2 ln delta <= sum_i ln(1+(2r u_i+r^2 u_i^2)/d) <= frac(2r,d) sum_i (u_i+r u_i^2/2) <= -frac(2r,d) sum_i ln h_i. $
For the last step use $-ln(1-u)>=u+u^2/4$ for $-1<u<1$, by differentiation. Thus $delta (product_i h_i)^(r/d)<=1$. Multiplying the supporting power bounds and applying the determinant comparison now gives
$ (product_i V_i)^(1/d) <= F(A_0,1) (delta (product_i h_i)^(r/d))^alpha <= kappa_k rho_k. $
Since $0<r<1/2$, equality requires all $u_i=0$ and hence $p=0$ by spanning. Theorem 9 then gives exactly the asserted equality case. #h(1fr) $square$

= Angles along higher faces

Write $n=k+1$. A face of codimension $q$ lies on a set $I$ of $q$ facets. Its normalized internal angle is the probability that a standard Gaussian direction satisfies the corresponding inward inequalities. Indeed projection perpendicular to the face is again standard Gaussian in that subspace. Write $u_i$ for the outward unit facet normals, with Gram matrix $G$. Then the angle equals the negative orthant probability with covariance $G_(I I)$. The normalized facet areas $w_i>0$ satisfy $sum_i w_i u_i=0$ by the divergence theorem. For a regular simplex $G=G_0$ has diagonal one and off-diagonal entries $-s$, $s=1/(n-1)$.

*Theorem 11.* In every dimension $k>=3$, among simplices the minimum internal angle along faces of codimension three is uniquely maximized by the regular simplex. For every $2<=q<=k-1$ the regular simplex is a strict local maximizer of the minimum along codimension-$q$ faces, up to similarity. These are cases of \[AK, Conjecture 2.4\]. The global codimension-two case is the dihedral theorem of Maehara \[M, Theorem 1\].

*Three facets.* The case $n=4$ follows from Theorem 9. Suppose $n>=5$ and put $x_(i j)=-u_i dot u_j$. For a triple $i,j,l$ the angle is
$ 1/8 - frac(arcsin x_(i j)+arcsin x_(i l)+arcsin x_(j l),4 pi). $
Expand the three halfspace indicators in signs: odd terms vanish and the mean product of two signs is $2 arcsin(u_i dot u_j)/pi$ by planar rotation invariance. Thus it suffices to find a triple for which the numerator is at least $3 arcsin s$.

Choose $i$ of maximum weight $w=w_i$ and then $j!=i$ maximizing $x_(i j)+a(w_i+w_j)$, where $a=n^2/((n-1)(n-4))$. Write $x=x_(i j)$, $r=w_i+w_j$. Averaging over $j$ with weights $w_j/(1-w)$ and using Cauchy–Schwarz gives
$ x+a r >= w/(1-w)+a(w+(1-w)/(n-1)) >= s+2a/n. $
The last inequality follows from $w>=1/n$ and is strict unless all weights are equal. If weights are equal but the normals are not regular, choose $i$ in a nonconstant off-diagonal row, making the first inequality strict. Averaging over the remaining indices gives some $l$ with
$ x_(i l)+x_(j l) >= frac(r(1-x),1-r) =: 2y >=0. $
For $b,c in [-1,1]$ with $b+c>=0$, $arcsin b+arcsin c>=2 arcsin((b+c)/2)$: at fixed sum the derivative of arcsine increases with absolute argument. The last two arcsines thus contribute at least $2 arcsin y$.

We claim $x+2y>=3s$ and $x+y>=0$. For $r>=1/2$, $x+2y>=1>3s$ and $x+y>=(x+1)/2$. Otherwise
$ f(r)=frac(3s-(1+3s)r,1-2r) $
is concave with $f(2/n)=s$ and $f'(2/n)=-a$. The preceding bound gives $x>=s-a(r-2/n)>=f(r)$, exactly what is needed for $x+2y>=3s$, strictly for nonregular normals. Furthermore $r<=min(2w,1/2)$ gives
$ x >= w+a(w+(1-w)/(n-1)-min(2w,1/2)) >= 1/4 - n^2/(4(n-1)^2)>-s, $
since the piecewise affine lower bound has minimum at $w=1/4$. Thus $x+y>=0$ also in this case. Apply the two-variable arcsine inequality to $x,y$ and then convexity on $[0,1]$ to $(x+y)/2,y$ with weights $2/3,1/3$. This gives the desired sum, strictly above the regular value for nonregular normals. Facet normals determine a simplex up to translation and scale: translating its incenter to zero and scaling its inradius to one fixes every supporting plane.

*The local assertion.* Fix $2<=q<=n-2$. Put $H=G-G_0$ and use the Frobenius norm. Since $det G=0$ and the adjugate of $G_0$ is a nonzero multiple of the all-ones matrix, $sum_(i<j) H_(i j)=O(norm(H)^2)$. For each $q$-set $I$ the angle has expansion
$ omega_I(G)=omega_I(G_0)+b_(n q) sum_(i<j in I) H_(i j)+O(norm(H)^2), quad b_(n q)>0. $
Indeed the principal submatrices are positive definite near the reference matrix. Differentiating the Gaussian density with respect to a simultaneous symmetric pair of off-diagonal entries gives its mixed spatial derivative in those coordinates, as is seen by differentiating the Fourier transform. Integrating over the orthant gives the positive boundary integral with both coordinates set to zero. Symmetry gives the same derivative for each pair, and derivatives through order two are dominated by a polynomial times a fixed Gaussian in a sufficiently small neighborhood.

The map taking pair entries to their sums on $q$-sets is injective. If all sums vanish, swapping $i$ and $j$ shows that every $(q-1)$-subset sum of the differences $H_(i l)-H_(j l)$ on the other $n-2$ indices vanishes. Since $1<=q-1<=n-3$, a second swap makes these differences constant, hence zero. All pair entries are therefore equal and must vanish. On the unit sphere of pair arrays of total sum zero the smallest subset sum is thus strictly negative, since the average is zero. By compactness it is bounded away from zero. Subtract the mean off-diagonal entry of $H$, which is $O(norm(H)^2)$, and rescale. The expansion gives a deficit of at least $c_(n q) norm(H)$ for all sufficiently small $H$, for a constant $c_(n q)>0$. #h(1fr) $square$

*Global stability in codimension three.* Let $n>=5$, $L=(n-4)/n$ and $e$ be the largest triple sum of arcsines minus $3 arcsin s$. The regular angle minus the smallest actual angle satisfies
$ e/(4 pi) >= frac(L^2,744 pi n^2) norm(G-G_0). $
Here are details. Set $delta=max_i w_i-1/n$. The selected pair satisfies $x-s+a(r-2/n)>=delta$ since the derivative of $w/(1-w)$ is at least one. For $r<1/2$,
$ (1-r)(x+2y-3s)=(1-2r)(x-s)+(1+s)(r-2/n) >= (1-2r)delta+2a(r-2/n)^2. $
The arcsine argument gives $e>=x+2y-3s$. For $r<=2/n+L/4$ the linear term gives $e>=L delta/2$; otherwise the quadratic term gives $e>=a L^2/8>=L delta/4$ since $a L>=1$ and every weight is at most $1/2$ by the triangle inequality. For $r>=1/2$ use $e>=1-3s$. Thus $delta<=4e/L$.

Write $t_i=max(0,1/n-w_i)$ and $P_(i j)=max(0,x_(i j)-s)$ for $i!=j$. For any pair with $x>s$ the same averaging gives $e>=x+2y-3s$ (trivial if the right side is negative). The identity just displayed yields
$ P_(i j)<=2/L (e+(1+s)(t_i+t_j)). $
Indeed for $r<=2/n$ we have $1-2r>=L$. For $2/n<=r<=1/2$ the middle expression in the identity is affine in $r$ and is at least $L(x-s)/2$ at both endpoints. For larger $r$ use $1-3s$ again. Since $sum_i t_i<=n delta$ and $sum_i w_i t_i<=delta$,
$ S:=sum_(i!=j) w_j P_(i j)<=2n e/L+4(1+s)n delta/L. $
The weighted row sums of $x_(i j)-s$ are $(1+s)(w_i-1/n)$, so the weighted absolute sum is $2S$. Entries with at least one endpoint of weight at least $1/(2n)$ have total absolute sum at most $8n S$ by symmetry. There are at most $2n^2 delta$ smaller weights, so the remaining block has Frobenius norm at most $2(1+s)n^2 delta$. Adding and using $s<=1/4$ gives $norm(G-G_0)<=186 n^2 e/L^2$.

The order $n^(-2)$ cannot be improved uniformly. Duplicate one of $n-1$ regular normals and split its weight in half. The Gram distance is at least one, but $e=3(arcsin(1/(n-2))-arcsin(1/(n-1)))$ has order $n^(-2)$. For genuine simplex normals tilt the duplicates by equal and opposite small angles into a new orthogonal direction and divide their weights by the cosine before renormalizing. The normals now span with a unique positive dependence. They bound a simplex: the weighted slacks of the inequalities $u_i dot x<=1$ identify the intersection affinely with the probability simplex. Pass to the limit.

= All face dimensions for orthocentric simplices

*Theorem 12.* For an orthocentric simplex (the altitudes concur), in every codimension $2<=q<=k$ the minimum internal angle is at most the corresponding regular angle, with equality only for a regular simplex. The face on the largest parameters defined below minimizes the angle. Thus the comparison in \[AK, Conjecture 2.4\] holds throughout this family, including obtuse simplices.

*Proof.* Place the orthocenter at zero. Each vertex $v_i$ is perpendicular to every difference between other vertices, so distinct vertices have a common inner product $c$. Put $a_i=norm(v_i)^2-c$. Then $norm(v_i-v_j)^2=a_i+a_j$ for distinct indices, so at most one $a_i$ is nonpositive. Compare \[KS, Proposition 3.1\] and the orthocentric angle formulas there.

Let $F$ consist of the $h=n-q$ vertices with largest parameters. These parameters are positive. Set $lambda=(sum_(i in F)1/a_i)^(-1)$ and $b=sum_(i in F)(lambda/a_i)v_i$. Pairing with vertices shows $b dot v_i=c+lambda$ on $F$ and $b dot v_j=c$ off $F$. Thus the rays $v_j-b$ off the face are perpendicular to all its directions. They generate its transverse cone and have Gram matrix $"diag"(a_j : j in.not F)+lambda J$, with $J$ all ones. For $a=min_(i in F) a_i$ we have $lambda>=a/h$ and every outside parameter is at most $a$. Consequently the inner products between distinct normalized rays are at least $lambda/(a+lambda)>=1/(h+1)$, the regular value.

For a positive definite unit-diagonal ray Gram matrix $A$, the normalized angle equals
$ (2 pi)^(-q/2) sqrt(det A) integral_(RR_+^q) exp(-x^sans(T) A x/2) dif x, $
by the Gaussian change of variables. When all off-diagonal entries are at least $u=1/(h+1)$, the integral is at most its value at constant off-diagonal $u$, strictly unless all are $u$. The same weak inequality holds for the determinant: average over simultaneous permutations and use concavity of log determinant, then use that $(1-t)^(q-1)(1+(q-1)t)$ decreases for $0<=t<1$. Hence this face alone proves the bound. Equality forces $lambda=a/h$ and every outside parameter equal to $a$, whence all distances are equal.

*Which face is smallest?* In fact the face selected above minimizes the internal angle among all faces of that dimension. For an arbitrary face use the same transverse Gram formula. If the face contains a zero parameter use its vertex as the affine center and $lambda=0$. If it contains a negative parameter $b$, let $W$ be the sum of reciprocals of the positive parameters on this face. Then $1+b W>0$: for $W>0$ the squared distance from that vertex to the reciprocal-weighted center of the positive vertices is $b+1/W>0$. The affine center in the formula may lie outside the face, but projecting the rays from any relative-interior point modulo the face directions gives the same vectors.

Compare a common set of $h-1$ positive parameters with reciprocal sum $W$, augmented by $a$ or $b$, where $a>b$ and $a>0$. Put $lambda_a=a/(1+a W)$ and define $lambda_b$ likewise. For the first face normalize just the exchanged ray (the one indexed by $b$) to unit length. Writing its coefficient as $t$ and the other coefficients as $z_j$ with sum $S$, the quadratic form in the Gaussian integral is
$ t^2+sum_j a_j z_j^2+lambda_a S^2+2 frac(lambda_a,sqrt(b+lambda_a)) t S. $
The second face interchanges $a,b$. Both normalized Gram determinants agree, since eliminating the unit coordinate leaves the same Schur complement $"diag"(a_j)+frac(a b,a+b+a b W) J$. Both displayed varying coefficients are strictly larger for the first face: $lambda_a>lambda_b$ and the cross coefficient without the factor two is
$ frac(a,sqrt((1+a W)(a+b+a b W))), $
which increases in the numerator parameter when the shared factor $a+b+a b W$ is held fixed. Hence the first angle is strictly smaller since $q>=2$. First exchange any exceptional nonpositive parameter on the face for a positive one outside; subsequent exchanges sort the positive parameters. Ties give identical angles by symmetry. #h(1fr) $square$

The argument does not show that an arbitrary simplex has a face with this simultaneous ray comparison.

= Global comparisons beyond three facets

*Theorem 13.* Let $n=k+1$, $4<=q<=n-2$. For the outward unit facet normals put $X=(x_(i j))$, with $x_(i j)=-u_i dot u_j$ off the diagonal and zero diagonal. Write $X_I$ for a principal submatrix and $w_i$ for the normalized facet areas. The least internal angle along codimension-$q$ faces is at most the regular value $p(n,q)$, with equality only up to similarity to a regular simplex, in each of these cases:

- $q=4$ and $n>=26$, without any further hypothesis;
- in each row the positive parts of any $q-1$ off-diagonal entries sum to at most $1/2000$;
- on every nonempty $I$ of size at most $q$, $norm(X_I)_"op"<=10^(-4)$ and, if $X_I$ is entrywise nonnegative, $1^top X_I 1<=10^(-8) abs(I)$. The latter test may be dropped if $q max_i w_i<=0.001$;
- all dihedral angles are nonobtuse, and either $k>=4000 q^2$ or $n-q>=10^10 q(1+ln q)$.

In particular either $max_(i!=j) x_(i j)<=1/(2000(q-1))$ or the single restricted norm test with $10^(-8)$ suffices, even with both signs present. The last range allows codimension of order $k/ln k$. The conclusions concern the minimum, not the product.

Write $s=1/(n-1)$, $M=max_(i!=j) x_(i j)$, $H_(i j)=x_(i j)-s$ off the diagonal, $H_(i i)=0$, $y_i=(1+s)(w_i-1/n)$. By the area identity of Theorem 11,
$ X w=w, quad H w=y, quad T:=w^top y=norm(y)^2/(1+s), quad w_i<=M/(1+M), quad M>=s. $
Every proper subfamily of normals is independent: pair them with the edges from a vertex on all the corresponding facets. Its angle $p_I$ is also the *positive* orthant probability for covariance $A_I="Id"-X_I$, by symmetry. We seek a strict witness $p_I<p(n,q)$ whenever the normals are not regular. Regular normals determine a regular simplex: translate the incenter to zero and scale the inradius to one.

== A cut of a spherical triangle with Gaussian noise

We need a way to extend a triple of facets without losing too much of its angular deficit. Let $D$ be uniform on a full-dimensional closed spherical triangle in an open hemisphere of $S^2$. If $v$ is a unit vector with $v dot EE D>=0$ and $lambda>=0$, then
$ EE F(lambda v dot D)>=1/2-min(1/18,0.017 lambda^3), quad F(y)=EE Phi(chi_3 y)=1/2+frac(arctan y+y/(1+y^2),pi). $
Here $Phi$ is the standard normal distribution function and $chi_3$ an independent standard Gaussian length in three dimensions. Differentiating the integral gives $F'(y)=2/(pi(1+y^2)^2)$.

In gnomonic coordinates $D(z)=(z,1)/sqrt(1+norm(z)^2)$ the support is compact convex and the angular weight is $f=(1+norm(z)^2)^(-3/2)$. Uniform planar probability is $1/2$-concave by Brunn–Minkowski. Apply Fradelizi–Guédon localization (#link("https://arxiv.org/abs/0807.0080")[§4, Theorem \[FG\]]) to probabilities of this concavity on the support, with nonnegative integral of $f v dot D$, maximizing the integral of $f$ times the asserted lower bound minus $f F(lambda v dot D)$. Both integrands are continuous and the objective is linear. An atom satisfying the constraint suffices immediately; otherwise it suffices to treat an affine nonnegative density on a segment with equality in the mean constraint.

On the great-circle arc the weighted density is $a_0 cos theta+b_0 sin theta$: measured from the closest point of the line to the planar origin the line coordinate is proportional to the tangent, the Jacobian to the squared secant and $f$ to the cubed cosine. Unless identically zero the cut coordinate can be written as a positive multiple of $sin theta$ on $[-a,b]$, $a,b>0$, $a+b<pi$, by the mean constraint. Absorb the multiplier (at most one) in $lambda$. Extend the density by zero. Its difference from its reflection on the positive side has the sign of $b_0$ on the common interval, then the opposite sign by the zero sine moment. The sine on the unmatched tail is at least as large as on the common interval since $a+b<pi$. If $b_0>=0$, the decreasing ratio $(F(lambda x)-1/2)/x$ for $x>0$ therefore gives expectation at least $1/2$ (symmetry for $b_0=0$).

Otherwise $b>a$, $c=-b_0/a_0>0$, $b<=arctan(1/c)$. Put $A=sin a$, $B=sin b$. In $x=sin theta$ the density up to scale is
$ p(x)=1-c x/sqrt(1-x^2), quad -A<=x<=B, quad 0<A<B<1, quad c B<=sqrt(1-B^2). $
For $x>0$, $p(x)-p(-x)$ changes from negative to positive. Its integral is nonpositive by the zero first moment, and remains so after weighting by the decreasing $1-F(lambda x)$. Thus $EE F(lambda x)>=Pr(x>=0)$.

*The constant bound.* Set $L=integral_0^B p(x) dif x$, $d=1/(2L)$, $v=sqrt(1-B^2)$, $z=c B<=v$. Concavity gives $1-x/B<=p(x)<=1-c x$ on $[0,B]$, hence $c<=d<=1/B$. Compared to $(1-d x)_+$ on the positive side, $p$ has equal mass and crosses from above to below by concavity, so its first moment is no larger. On the negative side $p(-x)<=1+d x$ for $0<=x<=A$. Indeed centering gives $B^2-A^2>=2c B^3/3$, and
$ sqrt(1-A^2)>=sqrt(v^2+2z(1-v^2)/3)>=2z-2z^2/(1+v)=2c L. $
For the second inequality substitute $z=v u$. The degree-$(5,5)$ Bernstein coefficients of $50((3v^2+2z(1-v^2))(1+v)^2-12z^2(1+v-z)^2)$, rows indexed by the degree in $v$, are
$ mat(0,0,0,0,0,0; 0,4,8,12,16,20; 15,27,33,33,27,15; 75,99,93,69,39,15; 240,272,208,120,56,40; 600,600,360,120,0,0). $
This identity follows by expansion. The model $1-d x$ on $[-1/(2d),1/d]$ is centered. Its negative part fills the pointwise density bound nearest zero first. Since the actual negative first moment in magnitude is no larger, neither is the negative-side mass. Thus the positive fraction is at least $4/9$.

*The cubic bound.* Scale $x$ by $B$ and put $t=A/B$. The density on $[-t,1]$ is $1-h(x)x$, with $h$ even, nondecreasing in $abs(x)$ and at most one. Centering implies $(1-t^2)/2<=(1+t^3)/3$, so $t>=1/2$. The mass is at least $(1+t)^2/2$ by integrating separately on $[-t,t]$ and $[t,1]$. Replacing $h$ by its $x^2$-weighted mean $3(1-t^2)/(2(1+t^3))$ can only increase the unnormalized integral of $(1/2-F(lambda B x))(1-h(x)x)$: use reversed Chebyshev against the decreasing ratio $(F(lambda B x)-1/2)/x$ in $abs(x)$. The replacement density is centered and its difference from reflection is negative then positive on the positive side. Put $g(y)=1/2-F(y)+2y/pi$. The ratio $(4y^3/(3pi)-g(y))/y$ increases for $y>0$ since its numerator vanishes at zero and has second derivative $(8y/pi)(1-(1+y^2)^(-3))>=0$. Integrating against the single crossing and canceling the linear term thus bounds the loss by $4(lambda B)^3/(3pi)$ times the affine third moment integral divided by the original mass. The third moment integral divided by $(1+t)^2/2$ equals
$ frac(-1+3t-3t^3+t^4,10(1-t+t^2))<=0.04. $
Indeed $7-17t+2t^2+15t^3-5t^4$ has second derivative at least $34$ on this interval and value $1/81$, slope $-7/27$ at $2/3$. Now $0.16/(3pi)<0.017$, proving the cut estimate.

== Four facets: excluding a large pair

Take $0<s<=0.04$, $m=6.16s$. Put $Delta=8pi(1/16-p)$ for a four-coordinate orthant probability. Differentiating the density in a symmetric covariance pair gives its mixed spatial derivative by Fourier transformation. Integrating twice over the orthant gives the density integral with both coordinates zero. Thus decreasing entries of $X$ along a positive definite covariance segment increases $p$, and
$ partial_e Delta=frac(2 theta_e,pi sqrt(1-x_e^2)), quad theta_e=arccos z_e, $
where $z_e$ is minus the conditional correlation on the opposite edge given the coordinates of $e$ zero. On the regular path $x_e=u$, $z_e=u/(1-2u)$, so integration gives
$ Delta_"reg"<=6(arcsin s-s^2/pi)<=6s-1.6s^2 $
using $arcsin s-s<=0.17s^3$ by the series.

Assume there is no strict witness. For every triple write $R=sum_e arcsin x_e$. In its three-span, the cone of positive inequalities cuts out a spherical triangle in an open hemisphere (use the sum of the three normals). Each of these normals pairs positively with the angular centroid. By positive dependence some outside normal pairs negatively. Its perpendicular residual has positive length. Apply the cut estimate with the negative projection divided by that length as $lambda v$, using the independent Gaussian in the residual direction. Rejection has conditional probability at least $4/9$. Theorem 11 gives triple probability $1/8-R/(4pi)$, so on this extension $Delta>=(10/9)R-pi/18$. Consequently
$ R<=tau:=0.1575+5.4s<=0.3735. $
A maximizing pair $12$ extends to a third index with $x_(1 3)+x_(2 3)>=0$ since the outside weighted sum is $(w_1+w_2)(1-M)$. Thus $arcsin M<=tau$. Every raw triple sum is also at most $tau$: otherwise it exceeds $M$, so each two entries sum positively, and odd monotonicity of $arcsin x-x$ gives $R$ at least the raw sum.

Suppose $M>=m$. Relabel the chosen pair so $w=x_(1 3)>=abs(x_(2 3))$. Decrease $x_(2 3)$ to $-w$, obtaining the model covariance
$ C=mat(1,-M,-w; -M,1,w; -w,w,1), quad delta=1-2w^2/(1+M)>0. $
For $Y$ Gaussian with this covariance, $C^(-1) EE[Y mid Y>=0]$ is a positive multiple of
$ alpha=(pi/2+theta,pi/2-theta,arccos((M-w^2)/(1-w^2))), quad sin theta=w sqrt(frac(1-M,(1+M)(1-w^2))), $
with $theta in [0,pi/2]$. Integrate the negative density gradient on the orthant: each coordinate is proportional to the remaining bivariate probability conditional on that coordinate being zero. The original triple covariance times $alpha$ is entrywise positive as well. Indeed the last coordinate is at most $pi/2-theta$ since $(M-w^2)/(1-w^2)>=w/(1+w)>=sin theta$, so any two sum to at most $pi$, while each is at least $arccos(0.374)>1.187>0.374pi$. Positive dependence therefore gives an outside star $(x_(i 4))_(i<=3)$ with nonnegative scalar product with $alpha$. Decrease one entry to obtain a vector $t$ with $alpha dot t=0$.

Writing $(i,j,l)=t/M$, the explained variance of coordinate four in the model is $Q=M^2 Q_0$, where elimination gives
$ Q_0=frac((i+j)^2,2(1-M))+frac((i-j)^2,2(1+M))+frac((l+w(i-j)/(1+M))^2,delta). $
The coordinates are at most one. With just one positive coordinate this vector lies in the convex hull of zero and the vectors with one unit positive coordinate and one balancing negative coordinate. With two positive coordinates $b,d$ and remaining index $h$, the raw triple caps give
$ b+d<=(T_0-r)/M, quad T_0=0.1575+5.4 min(0.04,M/6.16), $
where $r=-w,w,M$ for $h=1,2,3$ respectively. Thus by convexity of $Q_0$ take zero and, for each $h$, the choices $(1,0),(0,1),(1,v),(v,1)$ with $v=min(1,max(0,(T_0-r)/M-1))$, balancing the last coordinate. This enlarges the polygon if the cap is below one.

Here and below we give the subdivisions and bounds for the finite interval calculations; arithmetic conventions are specified at the end of the four-facet proof. Divide $[0,0.374]$ for $M$ and $[0,1]$ for $w/M$ into $100$ and $16$ equal intervals. Set $v=1$ on the first $M$ interval. Taking the maximum over these twelve vertices in each cell gives $Q<0.465$. Hence the model covariance is positive definite, justifying all decreases by the straight segment from the original covariance. Conditional on the model triangle, the fourth Gaussian has mean term $-t^top C^(-1)Y$ and independent noise of variance $1-Q$. The conditional expectation of that term on the positive orthant is zero. Its linear functional has length $sqrt(Q)$ in standard Gaussian coordinates. Thus retention is at most $1/2+0.017(Q/(1-Q))^(3/2)$ by the cubic estimate. The model triple has $R=arcsin M$, giving
$ Delta/M>=1+M^2/6+3M^4/40-0.017(pi-2 arcsin M) M^2 (Q_0/(1-M^2 Q_0))^(3/2). $
On the same cells this lower bound exceeds by more than $0.011$ the smaller of
$ 6/6.16-frac(1.6 min(M,0.2464),6.16^2), quad (6 dot 0.04-1.6 dot 0.04^2)/M $
(omit the second on the first cell). This minimum bounds $Delta_"reg"/M$ from above since $s<=min(0.04,M/6.16)$. This contradiction leaves $M<m$.

== Averaging opposite entries

Consider any four-set of raw sum $2t>=6s$. Write $a=x_(1 2)$, $A=x_(3 4)$, $b=x_(1 3)$, $B=x_(2 4)$, $c=x_(1 4)$, $C=x_(2 3)$. The average of the two triple sums containing $a$ is $t+(a-A)/2$, so each opposite difference has magnitude at most $2(tau-3s)<=0.507$. We show that averaging each opposite pair to its mean can only increase $p$.

Fix the means and maximize $p$ in the compact box of entries at most $m$ and opposite differences of magnitude at most $0.510$, without further triple constraints. If all means are positive, all absolute entries are at most $m$ and $3m<1$. Otherwise choose any nonpositive mean $-h=(a+A)/2$, ordering $a>=A$. Put
$ d=a-A, quad p_1=(b+B)/2, quad p_2=(c+C)/2, quad r=b-B, quad u=c-C, quad K=b B+c C. $
The determinant bound below applies even if $d$ is not the largest difference. Hence the entire box is positive definite by connectedness: at its center the eigenvalues are $1-t$ and $1+t-2x$ for the three means $x$, all positive since $3s<=t<=3m$.

At a noncentral maximizer relabel so $d>0$ is the largest absolute difference, now allowing either sign of $h$. Write $A_1=sqrt(1-a^2)$, $A_2=sqrt(1-A^2)$, $D$ for the square root of the determinant, $e,f$ for the edges of $a,A$. Elimination gives $theta_e=pi/2-arctan y_e$, $y_e=L_e/(D A_1)$ and likewise for $f$ with $A_2$, where
$ L_e=(1-a^2)A+2p_1 p_2+r u/2+a K, quad L_f=(1-A^2)a+2p_1 p_2-r u/2+A K, $
$ L_f-L_e=d R, quad R=1+a A-K-r u/d. $
We claim $theta_e/A_1>theta_f/A_2$, contradicting maximality by slightly decreasing $a$ and increasing $A$. For $h<0$, $A_1<A_2$ and $R>=1-6m^2-2m>0$: here $d<=2m$, $a A>=-m^2$ and $p_1+p_2>=-m$, $p_i<=m$ imply $K<=5m^2$. Now $(pi/2-arctan(L/(D v)))/v$ decreases in $L$ and in $v>0$, the latter since $theta-sin theta cos theta>0$.

For $h>=0$ it suffices to show
$ R A_2(A_1+A_2)/2+h L_f > h A_1 theta_f D (1+(y_e^2+y_e y_f+y_f^2)/3). $
Indeed $A_1-A_2=2h d/(A_1+A_2)$, so this first gives $y_f>y_e$. Jensen for $1/(1+x)$ at $x=y^2$ along the interval gives $theta_e-theta_f>=(y_f-y_e)/(1+(y_e^2+y_e y_f+y_f^2)/3)$, proving the claim by rearrangement.

*Bounds for the box.* Tile $0<=h<=0.3728$, $0<=d/2<=0.255$ by rectangles $[l,H] times [o,P]$ of width $0.02$, clipping the last intervals. Set $m_0=0.2464$, $J=0.3728-l$. Since $p_1+p_2>=h+3s$ and $p_i<=6.16s$, we have $h<=9.32s$, $abs(p_i)<=m_0$, $abs(r)+abs(u)<=2J$. Thus $abs(r u)<=J^2$, $-J^2<=K<=2m_0^2$ and, when $d$ is largest, $abs(r u)/d<=J$. By concavity on $h/9.32<=s<=0.04$,
$ p_1 p_2>=6.16s(h-3.16s)>=p_0:=min(0.4225l^2,m_0(l+0.12-m_0)). $
Put $a_0=max(H-o,P-l)$, $b_0=H+P$, $U=sqrt(1-b_0^2)$, $V=sqrt(1-a_0^2)$, $W=sqrt(1-max(0,l-P,o-H)^2)$. Then $U<=A_2$, $V<=A_1<=W$. Expansion gives the determinant
$ A_1^2 A_2^2-2(1+a A)(p_1^2+p_2^2)+8h p_1 p_2-(1-a A)(r^2+u^2)/2+d r u+(b B-c C)^2. $
It is bounded below by
$ D_-^2:=U^2 V^2-4(1+H^2)m_0^2+8 min(H p_0,l p_0)-2(1+P^2)J^2-2P J^2. $
The rectangles give $D_->0.499$. After positive definiteness follows, block determinant comparison gives $D<=D_+:=W sqrt(1-(l+o)^2)$. Let $K_0=max(2m_0^2,J^2)$ and set
$ L=min((o-H)(1-(l+o)^2),(o-H)U^2)+2p_0-J^2/2-2b_0 m_0^2, $
$ E=max(b_0-2p_0+J^2/2+a_0 K_0,-(l+o)V^2+2m_0^2+J^2/2+a_0 K_0), $
$ G=max(-L,max(0,P-l)+2m_0^2+J^2/2+b_0 J^2), quad N=max(0,-L). $
Then $L_f>=L$, $abs(L_e)<=E$, $abs(L_f)<=G$. Write $T_0=((E/V)^2+(G/U)^2+E G/(U V))/3$ and $R_0=1+l^2-P^2-2m_0^2-J>0$. The difference in the sufficient inequality is bounded below on these rectangles by
$ R_0 U(U+V)/2-H N-H W(1.571+N/(U D_-)) max_(D in \{D_-,D_+\}) (D+T_0/D)>0.023, $
using convexity for the last maximum. This proves the averaging assertion.

== The three opposite means

In the averaged array let $x,y,z$ be the three means, $x+y+z=t$, and $C=1-x^2-y^2-z^2-2x y z>0$ the common triangle determinant. For an edge with entry $x$ the negative conditional correlation is $Z_x=((1-x^2)x+2y z+x(y^2+z^2))/C$, and
$ Z_x-Z_y=(x-y)(1-t)(1+t-2z)/C, quad sin theta_x=D sqrt(1-x^2)/C. $
Hence $theta_x/sqrt(1-x^2)=(D/C) theta_x/sin theta_x$ decreases in the ordering of $x$, since $theta/sin theta$ increases with $theta$. At fixed sum, transferring from a smaller to a larger parameter increases $p$. Suppose each parameter is at most $s+ell$ with $0<ell<=5.16s$ and $t>=3s+0.265ell$. By the eigenvalues above the transfer domain is positive definite. The largest probability occurs with two parameters $s+ell$ and the third $t-2(s+ell)$. Decreasing the third to $s-1.735ell$ can only increase it further.

Even this endpoint has probability strictly below regular. Put $b=1.735$, $X=1+5.16v$, $Y=1-5.16b v$, $x=s X$, $y=s Y$ for $0<=v<=1$. For parameters $(x,x,y)$ put $H=1-y-2x^2$, $Z=x(1+y)/H$, $U=y+2x Z$. The derivative of $Delta$ in $v$ is a positive factor independent of $v$ times
$ J(s,v)=2 arccos(Z)/sqrt(1-x^2)-b arccos(U)/sqrt(1-y^2). $
On the $20 times 100$ equal cells of $[0,0.04] times [0,1]$, $partial_s J < -0.176$. For this calculation use
$ Z_s=(X(1+y)+x Y+Z(Y+4x X))/H, quad U_s=Y+2(X Z+x Z_s), $
$ f=arccos(Z)/sqrt(1-x^2), quad f_s=f x X/(1-x^2)-Z_s/sqrt((1-x^2)(1-Z^2)), $
and likewise for $y,U$. At $s=0.04$ enclose $J$ on each of $1024$ equal $v$ intervals. Every nonempty prefix sum of their lower endpoints exceeds $0.404$ (full sum above $7.59$). The integral of this step-function lower bound is therefore positive up to every positive endpoint, also inside a cell by linearity. Integrate to $ell/(5.16s)$ to obtain the assertion.

Under no strict witness it follows, taking $ell=m-s$, that *every* raw four-sum is at most $A=(6+10.32 dot 0.265)s$. This nonlinear consequence will control the choice of the initial pair.

== Choosing four facets

Write $z=0.265$ and put
$ a=frac(2n,(n-4)(1-z)-4), quad b=frac((n-4)a-n,n-3), quad c=z a, quad P=max_(i<j) (H_(i j)+a(y_i+y_j)). $
These coefficients are positive. Unless regular, $P>0$: at a maximum $y_i>0$, averaging over partners by weights gives $P>=(a+(1-a w_i)/(1-w_i))y_i>0$ since $w_i<1/2$. If the maximum is zero all weights are equal, so some $H_(i j)>0$ by the row identities.

For any pair of total weight $r$ and entry $x$, sample two outside indices independently in proportion to the weights. Count an edge between coincident samples as $-1$, the negative inner product, not the zero matrix diagonal. By positive dependence the expected raw four-sum is
$ x+frac(2r(1-x),1-r)-frac(w_1^2+w_2^2-2w_1 w_2 x,(1-r)^2)<=A, $
since even a repetition costs at most $5m-1<=A$. Set $W_0=M/(1+M)<=1/5$. The final numerator is $(w_1^2+w_2^2)(1-x)+x(w_1-w_2)^2<=W_0 r(1-x)+M W_0^2$. Using $1-r>=3/5$ and $M<=1/4$ yields $x+(5/3)r(1-x)/(1-r)<=A+1/36$. Put $C=1-A-1/36>0$. Thus $u=1-8r/3>0$ and $x<=1-C(3/8+5/(8u))$. Applying the arithmetic–geometric mean inequality to the terms in $u$ and $1/u$ gives
$ P<=1-s-2a s-3C/8+3a(1+s)/8-sqrt(15C a(1+s))/4<0.446. $

For the current set $I$ of size $r$ let $S=sum_(i<j in I) H_(i j)$, $Y=sum_(i in I)y_i$, $W=sum_(i in I) w_i$, $V=sum_(i in I) w_i y_i$. Start with a maximizing pair and twice extend by maximizing $S+a_r Y$ at the new size, where $(a_2,a_3,a_4)=(a,b,c)$. Put $epsilon_r=a_r-a_(r+1)-1$. The weighted outside average of the gain is
$ -epsilon_r Y+frac(W Y+a_(r+1)(T-V)-sum_(i<j in I)(w_i+w_j)H_(i j),1-W). $
The last sum is at most $(r-1)W P-a((r-2)V+W Y)$ by the pair bound. For $r=2$ use $T-V>=-Y/n$; for $r=3$ use $V=Y/n+sum_(i in I)y_i^2/(1+s)$ to get $a V+c(T-V)>=(a-c)Y/n+a Y^2/(3(1+s))$. Since $epsilon_2=(2(1+a)-b)/(n-2)$ and $epsilon_3=(3+4a-c)/(n-3)$, the gain is at least
$ frac(D_r(1+s)(W-r/n)^2-(r-1)W P,1-W), quad D_2=1+a+epsilon_2, quad D_3=1+a+epsilon_3+a/3. $
With $L_2=0.111$, $L_3=0.355$, this is at least $-L_r P$ by completing the square, since
$ 4D_r(1+s)(L_r(1-r/n)-(r-1)r/n)-0.46(L_r+r-1)^2>0.023. $
For this and the bound on $P$ divide $[0,0.04]$ for $s$ into $200$ equal intervals. Use $1/n=s/(1+s)$, $a=2(1+s)/((1-3s)(1-z)-4s)$, $b=((1-3s)a-(1+s))/(1-2s)$ and the displayed formulas for $epsilon_r$ after multiplying numerator and denominator by $s$.

Thus $S+c Y>=0.534P>2z P$, so $S/2>z ell$ for $ell=P-a Y/2$. By adding opposite pair bounds each centered opposite mean is at most $ell$, hence $S/2<=3ell$ and $ell>0$. Replacing $ell$ by $min(ell,m-s)$ preserves both bounds on the means and the strict lower bound on $S/2$. The selected raw sum is greater than $6s$ and the three means sum to $3s+S/2>3s+z ell$. The preceding two comparisons give a strict witness, a contradiction.

*Reproducing the interval bounds.* All decimals in the proof are rational. For the four grids use enclosing intervals with endpoints rounded down and up to multiples of $10^(-12)$ at each operation. For products take the extremes of the four endpoint products; square by the minimum and maximum absolute values (minimum zero across zero); divide by multiplying by the interval of reciprocal endpoints in reverse order. Use monotone endpoints for minima and maxima and enclose each square root by adjacent grid points by squaring. Use $3.141592653589<=pi<=3.141592653590$ (Machin's formula with twelve terms of each arctangent series and the next-term error). For $arcsin x$ use $x sum_(j=0)^18 c_j (x^2)^j$ by Horner's rule, $c_0=1$, $c_j=c_(j-1)(2j-1)^2/(2j(2j+1))$. All interval arguments here have $abs(x)<=1/2$, so add $[-3,3] dot 10^(-12)$ for the tail, bounded by $2^(-39)/(1-1/4)$. Use $arccos x=pi/2-arcsin x$. The tests use whole cells, not point samples.

== Growing codimensions: a section criterion

For a positive definite Gram matrix $A$ of $q$ unit normals set
$ D(A)=det A max_(t>0) frac(product_i t_i^2,(t^top A t/q)^q). $
At a maximizer normalized to $t^top A t=q$ the unit vector $z=sum_i t_i u_i/sqrt(q)$ satisfies $sqrt(q)t_i u_i dot z=1$, as in Theorem 8. Compactness on the normalized nonnegative orthant gives existence and the product forces positivity. The section of the normal cone at $z dot x=1$ has vertices $sqrt(q)t_i u_i$ and centroid $z$. Its volume is proportional to $sqrt(D(A))$ by the pyramid determinant. The corresponding section of the positive dual has volume inversely proportional to this quantity by the centered-simplex volume product. By radial maximization in Theorem 8 its angle is at most that of a centered regular section of this latter volume, strictly increasing in volume by dilation. At the regular matrix $A_0=(1+s)"Id"-s J$, $J$ all ones, constant $t$ is optimal since at fixed sum it maximizes the product and minimizes the energy. Thus $D(A)>D(A_0)$ suffices for a strict witness.

Write $delta=q/n$, $r_0=1-(q-1)s$. Under the restricted norm test with $sigma=10^(-4)$, partition the indices into at most $4n/q$ blocks of size at most $floor(q/2)$. Every rectangular block has norm at most $sigma$ by the union test. By Cauchy–Schwarz and $X w=w$, $1<=norm(X)_"op"<=(4n/q)sigma$, hence $delta<=0.0004$. Under $q max_i w_i<=0.001$ we have $delta<=0.001$ directly. In either case $r_0>=0.999$.

On a $q$-set $I$ with $A=A_I$ and least eigenvalue at least $0.998$, the all-ones trial gives
$ ln(D(A)/D(A_0)) >= frac(2S,r_0(1+s))-0.998^(-2) sum_(i<j in I) H_(i j)^2. $
Indeed linearize the negative logarithm of the energy by convexity. The linear term of $ln det$ is $-2s S/((1+s)r_0)$ by the regular inverse; its absolute second derivative on the segment is at most $0.998^(-2) "tr"(H_I^2)$. For the restricted norm test and general $t>=1$ entrywise, put $F=t^top X_I t-sum_i(t_i^2-1)$. Then
$ ln(D(A)/D(A_0)) >= frac(F-q(q-1)s,r_0)-norm(X_I)_F^2. $
Here discard $2sum_i ln t_i>=0$, use $det A_0<=1$, linearize the energy term as before, and use $ln det A>=-norm(X_I)_F^2$ by the log series, trace zero and the norm bound. The Frobenius norm counts each edge twice.

== Choosing a set when the weights are small

Put $m=max_i w_i$, $epsilon=q m$. Assume $epsilon<=0.001$ and either the restricted norm test or the positive-row test. In the latter case the weight condition follows automatically: the largest $q-1$ positive parts in row $i$ contribute at most $m/2000$ to the weighted sum, and every remaining entry is at most $1/(2000(q-1))$. Thus $epsilon<=q/((q-1)1999)$. Also $abs(y_i)<=1.2m$.

Use new constants $b=1+5epsilon$, $c=q/8$, $C=b(q-1)+c$, $a_r=b(q-r)+c$. For $abs(I)=r<=q$ put
$ F(I)=S+a_r Y=sum_(i<j in I) K_(i j)+C Y, quad K_(i j)=H_(i j)-b(y_i+y_j) $
off the diagonal, $K_(i i)=0$. Write $P$ for the maximum over all such sets including the empty set, $U=max_i y_i$. Then $0.875q<=C<=1.13q$, $P>=C U$ by singletons, and $P>0$ unless regular by the equal-weight argument above.

At any size take a size maximizer with $F>=0$. Put $Z=P+q Y^-$, $Y^-=max(-Y,0)$. An independent half-subset has expected score $(F+C Y)/4<=P$. Hence $Y^+<=5P/q$, $abs(Y)<=5Z/q$, $sum_(i in I) abs(y_i)<=2q U+Y^-<=3Z$. Summing the scores of the two classes of any signs $xi_i$ gives
$ Q=sum_(i<j in I) K_(i j) xi_i xi_j<=4P-F-C Y<=4Z. $
For independent fair signs $EE Q=0$, $EE Q^2=sum_(i<j in I)K_(i j)^2$, $EE Q^4<=15(EE Q^2)^2$. Indeed only even degrees survive: paired edges cost at most $3(EE Q^2)^2$, and four-cycles at most $3 "tr"(abs(K_I)^4)<=12(EE Q^2)^2$ with entrywise absolute values. Interpolation gives $norm(Q)_2<=sqrt(15)norm(Q)_1<=8sqrt(15) Z$. Thus by Cauchy–Schwarz $sum_(i,j in I) abs(K_(i j))<=44q Z$ and $sum_(i,j in I) abs(H_(i j))<=51q Z$.

Let $d_i=sum_(j in I) H_(i j)$, $g_i=F(I)-F(I without \{i\})=d_i+(a_r+b)y_i-b Y$ for $i in I$, $L=sum_(i in I) w_i g_i$, $N=sum_(i in I) g_i^-$. Since $sum_(i in I) g_i=2F-C Y<=2Z$, $L<=m(2Z+N)$. Exchange $i$ for an outside index and average the comparison with weights $w_j/(1-W)$. Expanding both stars and using $H w=y$ gives
$ (1-W)g_i>=-(b-1)(Y-y_i)-b W y_i-L+b V+a_r T+sum_(l in I) w_l H_(i l). $
Summing negative parts with $V>=Y/n$ yields
$ (1-epsilon)N<=5epsilon(5+3)Z+3b epsilon Z+epsilon(2Z+N)+b epsilon Z/q+51epsilon Z. $
Thus $N<=0.10Z$, $L<=2.1m Z$. For $r<q$ the outside average of the gain on adjoining one index is
$ frac(-(b-1)Y-L+2b V+a_(r+1)T,1-W)>=-28m P. $
For $Y>=0$ use $Y<=5P/q$: the loss is at most $(25+2.1)m P/(1-epsilon)<28m P$. For $Y<0$ use $5epsilon>=(2.1m q+2b/n)/(1-epsilon)$. Start at any size attaining $P$ and use a size maximizer at each step. The successive maxima stay positive and at size $q$ give $F>=0.972P$, so $S=F-c Y>=0.347P+(q/8)Y^->=Z/8$.

For this last set the norm test gives $norm(X_I)_"op"<=0.0001$. Under the positive-row test, write $D_i=sum_(l in I) x_(i l)$ for $i in I$. In the exchange comparison the outside average of $sum_(l in I without \{i\}) x_(j l)$ has numerator
$ sum_(l in I without \{i\}) w_l (1-sum_(j in I without \{i\}) x_(j l))-w_i D_i>=-w_i D_i. $
Consequently $(1-W+w_i)D_i>=-c((1-W)y_i+V-T)>=-1.2c m$, so $D_i>=-0.151epsilon$. The absolute row sums are at most $2/2000+0.151epsilon<=0.001151$. In both cases $norm(X_I)_"op"<=0.001151$, hence $norm(K_I)_"op"<=0.001151+(q-1)s+2b q dot 1.2m<0.005$.

Take the signs of a centered Gaussian with covariance $"Id"+K_I/0.005$. The two-sign formula of Theorem 11 and $Q<=4Z$ give $(2/(0.005pi))sum_(i<j in I) K_(i j)^2<=4Z$. Also $sum_(i<j in I)(y_i+y_j)^2<=2q dot 1.2m dot 3Z<=0.0072Z$. It follows that
$ sum_(i<j in I) H_(i j)^2<=(sqrt(0.01pi)+1.005 sqrt(0.0072))^2 Z<0.070Z. $
The first section estimate now gives a strict witness.

== Large weights: varying the trial lengths

Assume the restricted norm and nonnegative-block tests, and $q max_i w_i>0.001$. Choose $c$ with $sum_i min(1,c w_i)=q$ by continuity, put $a=c w$, $H_0=\{i:a_i>=1\}$, $h=abs(H_0)$, $L=H_0^c$, $m=q-h$. Then $X a=a$, $h<q$ and $sum_(i in L) a_i=m$. Put $V=sum_(i in L)(a_i-delta)^2$, $C=h+V$. We have $C>=3.6 dot 10^(-7)$: if $h=0$ then $c=q$ and some $a_i-delta>0.0006$. Moreover
$ h+sum_(i in L)a_i^2=q delta+(1-delta)^2 h+V>=q(q-1)s+0.999C. $
Always include $H_0$ with trial lengths $a_i$. Select $m$ light indices with lengths one by a binary vector $z$ on $L$. Expanding at $a$ using $X a=a$, the second section estimate has energy saving
$ F=h+sum_(i in L)a_i^2+B(z), quad B(z)=2Delta(z)+(z-a_L)^top X_L(z-a_L), quad Delta(z)=a_L^top(z-a_L). $
Choose $z$ maximizing the modified score $G=B+Delta$ among binary choices and write $P=G(z)$.

*Rounding.* Every fractional $y in [0,1]^L$ of sum $m$ has $G(y)<=P+e$, $e=12b$, $b=10^(-8)$. Indeed maximize on this compact polytope. If the fractional coordinates $R$ are nonempty, let $p$ be their vector, $r=sum_i p_i$ a positive integer at most $q$. Small variations of sum zero on $R$ are feasible in both directions. Thus $X_R$ is negative semidefinite on the sum-zero space and $x_(i j)>=0$ there by testing $e_i-e_j$. Round two fractional coordinates at a time along their difference to one of the two endpoints with probabilities preserving both means. Each step removes at least one fractional coordinate; only the product of the chosen pair decreases in conditional expectation among products of distinct entries. Thus the final covariance $K$ has off-diagonal entries at most zero, row sums zero, $K_(i i)=p_i(1-p_i)$. The Laplacian quadratic form gives $K<=2 "diag"(p)$ in semidefinite order. For $T="Id"-p 1^top/r$, $K=T K T^top$ and $T$ maps into the sum-zero space. Hence the expected score loss is
$ -"tr"(X_R K)<=-2 "tr"(X_R T "diag"(p) T^top)=2p^top X_R p/r. $
For independent rounded sets $U,W$, $p^top X_R p=EE 1_U^top X_R 1_W$. By nonnegativity this is bounded by the expected full sum on $J=U union W$. For $abs(J)<=q$ that sum is at most $2b r$; otherwise average the given bound on uniform $q$-subsets of $J$ to get at most $b abs(J)(abs(J)-1)/(q-1)<=6b r$, since $abs(J)<=2r<=2q$. This proves the rounding bound even when $R$ has more than $q$ elements.

*Centered variation.* Write $B=B(z)$, $Delta=Delta(z)$. For $y=(z+a_L)/2$, $G(y)=P/4+3Delta/4$, so $B>=-4e/3$. Now let $R$ be the selected light indices with $a_i<=1/2$. Each other selected index is heavy or contributes more than $0.2$ to $V$. Each row of $X_I$ has squared norm at most $sigma^2$, so
$ norm(X_I)_F^2<=norm(X_R)_F^2+2sigma^2(h+5V). $
If $R$ is nonempty put $M="Id"-1 1^top/abs(R)$ there. Take signs $xi$ of a centered Gaussian with covariance $"Id"+X_R/sigma$. Their covariance $K$ has diagonal one and off-diagonal entries $(2/pi) arcsin(x_(i j)/sigma)$. Its norm is at most two: expand $(2/pi)arcsin$ entrywise on the entire covariance in positive powers with coefficients summing to one. Each Hadamard power has norm at most two by iterating the Schur product with a correlation matrix, a positive unital map preserving the order bounds $plus.minus 2 "Id"$. Thus
$ EE xi^top M X_R M xi >= frac(2,pi sigma) norm(X_R)_F^2-4sigma. $
Indeed $"tr"(X_R K)$ gives the positive term, while $M K M-K$ has rank at most two and norm at most two, as both terms lie between zero and $2 "Id"$.

Perturb $y$ on $R$ by $M xi/8$. The sum is unchanged, the original coordinates there are in $[1/2,3/4]$, and the perturbation has magnitude at most $1/4$. The expected linear variation vanishes. Apply rounding and subtract $G(y)$ to obtain
$ (2 norm(X_R)_F^2/(pi sigma)-4sigma)/64<=3B/4+e. $
For empty $R$ this follows from $B>=-4e/3$. Consequently
$ norm(X_I)_F^2<=(pi sigma/2)(48B_+ +64e+4sigma)+10sigma^2 C<=0.008 B_+ +6.5 dot 10^(-8)+10^(-7) C. $
The numerator $F-q(q-1)s$ is at least $0.999C+B_+-1.6 dot 10^(-7)$, positive and strictly larger than this cost since $C>=3.6 dot 10^(-7)$. The second section estimate finishes the restricted norm case.

== Nonobtuse dihedrals

Here $X$ is entrywise nonnegative. Write $h=n-q$, $eta=q/h$. For any $I$ of size $r<=q$, $d=X_I 1$, we have
$ ln(2^r p_I)<=-sum_i d_i/pi. $
Indeed along $"Id"-t X_I$, $0<=t<=1$, the precision matrix is entrywise nonnegative with diagonal at least one by the Neumann series: the spectral radius of $X_I$ equals its largest eigenvalue by nonnegativity, and is below one. Integrating the density in two positive coordinates costs at most $pi/2$ times the boundary density integral, by discarding all cross terms involving those coordinates in the exponent. Thus each pair derivative of the logarithm in the covariance is at least $2/pi$. Integrate along the path.

For independent standard half-normals with sum $S_j$ over $j$ terms, regular covariance rescaled to $"Id"-J/n$ gives
$ p(n,q)=2^(-q) sqrt(n/h) EE exp(-S_q^2/(2h)). $
In particular $ln(2^q p(n,q))>=-q^2/(2h)$ by Jensen and $EE S_q^2<=q^2$. If $k>=4000 q^2$ and the positive-row test fails, a $q$-set containing the offending star has $sum_i d_i>2/2000$, so the logarithmic upper bound is strictly smaller. Otherwise the positive-row proof applies.

Finally assume $h>=10^10 q(1+ln q)$ and argue by induction on $q$. For zero or one facet the probabilities are constant, for two use $M>=s$, and for three use Theorem 11. Assume no strict witness. Fix $1<=r<=q$ normals. Project the rest to their orthogonal complement and normalize. The new normals span in rank $n-r-1$ with positive dependence, hence are simplex normals (the weighted slacks of $u_i dot z<=1$ map the polytope affinely onto a probability simplex). The unnormalized Gram is the Schur complement of $A_I$, with nonpositive off-diagonal entries since $A_I^(-1)$ is entrywise nonnegative. Choose a completion by induction; $h$ is unchanged. Given any fixed first $r$ Gaussian coordinates $y>=0$, the remaining means are $-X_(I^c,I) A_I^(-1)y<=0$ with precisely the Schur covariance. The chosen completion thus has conditional orthant probability at most $p(n-r,q-r)$. Integrating gives
$ p_I>=p(n,q)/p(n-r,q-r)>=2^(-r) exp(-eta r). $
For $r=q$ no projection is needed. For the ratio tilt $S_(q-r)$ by the decreasing exponential of its negative square in the regular formula. Its mean only decreases, to at most $q-r$. Add the independent $S_r$ with mean at most $r$ and second moment at most $r^2$. Jensen on the remaining exponential gives the bound since $2(q-r)r+r^2<=2q r$ and the square-root factor is at least one.

We obtain $sum_i d_i<=pi eta r$. To control a high row sum, tilt a Gaussian $Y$ of covariance $A_I$ by $v>=0$. Completing the square and then moving the off-diagonal covariances up to zero gives
$ p_I<=exp(v^top A_I v/2) Pr(Y>=-A_I v)<=exp(norm(v)^2/2) product_i Phi((A_I v)_i). $
The same boundary derivative applies at arbitrary fixed thresholds. By concavity $ln Phi(y)<=-ln 2+sqrt(2/pi)y$. Taking $v=sqrt(2/pi)(d-1)_+$ gives $ln(2^r p_I)<=-norm((d-1)_+)^2/pi$. Since $d_i^2<=2d_i+2(d_i-1)_+^2$, it follows that
$ norm(X_I 1)^2<=4pi eta abs(I). $
This holds on *every* subcollection. For a nonnegative unit vector $v$ on $m<=q$ indices, order the coordinates decreasingly and put $v_(m+1)=0$. Expand the smaller coordinate in each pair into successive differences, and enlarge the upper triangle to the whole corresponding principal block. With $[j]$ denoting the first $j$ indices this gives
$ v^top X_I v<=2 sum_(j=1)^m (v_j-v_(j+1)) v_([j])^top X_([j]) 1<=4sqrt(pi eta) sum_(j=1)^m v_j (sqrt(j)-sqrt(j-1)). $
By Cauchy–Schwarz this is at most $4sqrt(pi eta(1+ln q))<10^(-4)$. Absolute values reduce all Rayleigh quotients to this case. Also $pi eta<10^(-8)$. The restricted norm and nonnegative-block tests therefore apply, completing the induction and the proof of Theorem 13. #h(1fr) $square$

The unrestricted codimension-four cases $5<=k<=24$ remain open here.

= A linear range for nonobtuse simplices

The logarithm in the last range of Theorem 13 comes from converting bounds on row sums to an operator norm bound. It is not necessary for the angle comparison.

*Theorem 13′.* There is an absolute $c>0$ such that if all dihedral angles are nonobtuse, $2<=q<=n-2$ and $q/n<=c$, the minimum internal angle along codimension-$q$ faces is at most $p(n,q)$, with equality precisely for a regular simplex up to similarity.

The proof here is asymptotic. The Lean proof gives the explicit range $q/n<=10^(-12)$.

Use the notation of Theorem 13, writing $delta=q/n$, $Q=q(q-1)s$, $r=1-(q-1)s$, $A="Id"-X_I$ on a $q$-set and $A_0$ for the regular covariance. For trial lengths $t>=1$ put $F=q-t^top A t$. The section criterion gives a strict witness if $D(A)>D(A_0)$. In particular, as $delta$ and $norm(H_I)_"op"$ tend to zero, the first section estimate gives
$ ln(D(A)/D(A_0)) >= 2S/(r(1+s))-O(norm(H_I)_F^2). $

== Reduction and choice of a block

If the theorem fails, take a sequence of nonregular nonobtuse simplices with every $q$-angle at least regular and $delta -> 0$. Replace each by a failing example with the same $n-q$ and smallest possible failing codimension at most the current $q$. The ratio $delta$ still tends to zero. By the dihedral comparison and Theorem 11 we may assume $q>=4$.

Put $eta=q/(n-q)$. For *every* set $U$ of $k$ facets, $1<=k<=q$, the projection and regular ratio argument at the end of Theorem 13 gives
$ 2^(-k) exp(-eta k)<=p(n,q)/p(n-k,q-k)<=p_U<=2^(-k) exp(-1/pi sum_(i,j in U) x_(i j)). $
Here the diagonal is zero. Indeed the projected simplex is nonobtuse and has the same $n-q$; minimality supplies the completion for $q-k>=2$, and for zero or one remaining facet the probabilities are constant. Thus the sum on each block is at most $pi eta k$. In particular $M=max_(i!=j) x_(i j)<=pi eta -> 0$. On every such block $X_U$ is entrywise nonnegative with norm below one by positive definiteness of its covariance.

First suppose $epsilon=q max_i w_i -> 0$. Use the small-weight selector of Theorem 13 up to, but not including, its terminal norm estimate. That calculation required no sign or norm test. It gives a $q$-set $I$, $Z>0$, $S>=Z/8$, $sum_(i in I) abs(y_i)<=3Z$, and for the centered selector matrix $K$ with off-diagonal entries $H_(i j)-(1+5epsilon)(y_i+y_j)$ and zero diagonal,
$ xi^top K_R xi<=8Z $
for every $R subset.eq I$ and every sign vector, by filling the remaining signs independently with mean zero. Also $q sum_(i in I) y_i^2=O(epsilon Z)$ since $abs(y_i)<=1.2 max_j w_j$. Use trial lengths one, so $F-Q=2S>=Z/4$.

Otherwise pass to a subsequence on which $q max_i w_i$ is bounded away from zero. As in Theorem 13 choose $a$ proportional to $w$ with $sum_i min(1,a_i)=q$. Put $H_0=\{i:a_i>=1\}$, $h=abs(H_0)$, $L=H_0^c$, $a'=a_L$, $m=q-h=sum_(i in L) a_i$, $V=sum_(i in L)(a_i-delta)^2$ and $C=h+V$. Then $C$ is bounded below by a positive constant (if $h=0$ use $a=q w$) and
$ h+norm(a')^2=q delta+(1-delta)^2 h+V>=Q+(1-o(1))C. $
Include the heavy indices with lengths $a_i$ and select $m$ light ones with lengths one. For their binary indicator $z$ on $L$, recall
$ F=h+norm(a')^2+B(z), quad B(z)=2Delta(z)+(z-a')^top X_L(z-a'), quad Delta(z)=(a')^top(z-a'). $
Maximize $G=B+Delta$ over the binary choices and write $P=G(z)$. The rounding argument of Theorem 13 gives $G(y)<=P+e$ throughout the fractional cube slice of sum $m$, with $e=12pi eta=o(1)$: its only block input is the sum bound just proved, with $b=pi eta$. In particular the argument still applies if the fractional support has more than $q$ elements.

Write $B=B(z)$ and $D_0=C+B_+$. At $y=(z+a')/2$ we have $P-G(y)=3B/4$, so $B>=-4e/3$ and $F-Q>=(1-o(1))D_0$. For any nonempty subset $R$ of selected light indices with $a_i<=1/2$, let $P_R$ project off its ones vector. Both perturbations $y plus.minus P_R xi/8$ on $R$ are feasible for any signs: the original coordinates are in $[1/2,3/4]$ and the changes have magnitude at most $1/4$. Averaging gives
$ xi^top P_R X_R P_R xi<=48B+64e=O(D_0). $

== A determinant comparison

Now $X$ denotes the selected $q$-block, entrywise nonnegative with norm below one. We control all nearly singular modes at once. For any trial $t>=1$ and positive semidefinite $S_0$ put $t'_i=sqrt(t_i^2+(S_0)_(i i))$. Cauchy–Schwarz gives $t'_i t'_j>=t_i t_j+(S_0)_(i j)$, so $(t')^top A t'<=t^top A t+"tr"(A S_0)$. Hadamard gives $product_i (t'_i)^2>=det("diag"(t_i^2)+S_0)$. Linearizing the negative logarithm of the energy at $r$ and using $det A_0<=1$ proves
$ ln(D(A)/D(A_0)) >= (F-Q)/r+ln det A+ln det("diag"(t_i^2)+S_0)-"tr"(A S_0)/r. $
In the eigenbasis of $X$ give $S_0$ eigenvalue $x/(1-x)$ for eigenvalues $x>=0.001$ and zero otherwise. Eventually
$ ln det A+ln det("Id"+S_0)-"tr"(A S_0)/r>=-0.501norm(X)_F^2+0.10 sum_i norm(X_(i dot))^3. $
Indeed add the zero trace of $X$. Each high mode contributes $x-x/r>=-0.001x^2$ eventually, while for $0<=x<0.001$ the series gives $ln(1-x)+x>=-0.501x^2+0.10x^3$. For $x=-u<=0$, $ln(1+u)-u>=-u^2/2+u^3/6$ on $[0,1]$ by integrating $t^2/(1+t)$. The sum of the cubed absolute eigenvalues dominates $sum_i ((X^2)_(i i))^(3/2)$ by Jensen in the spectral decomposition. We write $X_(i dot)$ for row $i$.

Use the original trial lengths of the rounded selection, or all ones for the small-weight selector. In the latter case call all indices light. Put $d_i=(X 1)_i$. Choose $tau -> 0$ with $M+delta=o(tau)$ and let $J$ consist of light indices with $d_i>tau$. Increase their lengths by $u=tau/8$. This increases $F$ by at least $2u sum_(i in J) d_i-(2u+u^2)abs(J)$ by nonnegativity. For the determinant with $S_0$, discard by monotonicity all diagonal increases above the identity except $alpha=2u+u^2$ on $J$. These add at least
$ (alpha-alpha^2/2)abs(J)-1000alpha norm(X)_F^2 $
to $ln det("Id"+S_0)$. Indeed conjugate the increment by $("Id"+S_0)^(-1/2)$, use $ln(1+y)>=y-y^2/2$ and $"tr"("Id"-("Id"+S_0)^(-1))=sum_(x>=0.001) x<=1000norm(X)_F^2$. The quadratic trace is at most $alpha^2 abs(J)$ by rank and norm. The net cost per changed coordinate is $(2+o(1))u^2+O(delta u)<u tau$. Hence, with $F$ still the original saving,
$ ln(D(A)/D(A_0)) >= (F-Q)/r+u sum_(i in J)d_i-0.502norm(X)_F^2+0.10 sum_i norm(X_(i dot))^3. $
The squared entries incident to $J$ cost at most $2M sum_(i in J)d_i=o(u) sum_(i in J)d_i$.

For the rounded selection the loss incident to heavy indices is at most $0.904h$ after the cubic saving: a heavy row of norm $v<=1$ costs at most $1.004v^2-0.10v^3<=0.904$, counting both orientations but taking the saving once. Light rows outside $J$ with $a_i>1/2$ number $O(V)$ and have norms at most $tau$. On the remaining $R$ the restricted matrix has norm at most $tau$ by row sums. If $R$ is nonempty, use the projected signs of Theorem 13 with covariance before taking signs $"Id"+X_R/tau$. The same rank-two estimate gives
$ 2 norm(X_R)_F^2/(pi tau)-4tau <= EE xi^top P_R X_R P_R xi <= O(D_0). $
Thus $norm(X_R)_F^2=O(tau(D_0+tau))=o(D_0)$, also for empty $R$. Since $F-Q>=(1-o(1))D_0$ and $D_0>=h$, the logarithmic section ratio is strictly positive.

For the small-weight selector let $R$ be the complement of $J$ in $I$. Then $norm(K_R)_"op"<=tau+O(epsilon+delta)=o(1)$ by the row sums of $X_R$ and the entrywise perturbation defining $K_R$. Choose $rho>0$ tending to zero with $rho>=norm(K_R)_"op"$. Take signs of a centered Gaussian with covariance $"Id"+K_R/rho$. The two-sign formula and the subcollection sign bound give
$ 2 norm(K_R)_F^2/(pi rho)<=EE xi^top K_R xi<=8Z. $
Hence $norm(H_R)_F^2=o(Z)$ by the bound on $q sum_(i in I) y_i^2$. If $J$ is empty use the first section estimate directly since $norm(H_I)_"op"<=tau+O(delta)$. Otherwise $norm(X_R)_F^2<=o(Z)+O(delta^2)$ and $delta^2=o(u sum_(i in J)d_i)$ since $u=tau/8$ and some $d_i>tau$. Use the last determinant bound with $F-Q=2S>=Z/4$, again giving strict positivity. This contradicts the assumed failure in both cases. Regular simplices attain the benchmark. #h(1fr) $square$

= Spherical vertex angles at prescribed volume

Here the constraint is the volume of the simplex itself, not its polar volume as in Theorem 8. The question arises by taking successive vertex figures. A vertex figure of a Euclidean simplex is spherical, and taking the figure at a second vertex gives the angle along the corresponding edge. More generally the active inequalities at a face are precisely those that remain after deleting the facets opposite its vertices. A comparison of minimum vertex angles at each prescribed spherical volume would therefore allow iteration of Theorem 9: the regular comparison angle increases with volume, and the vertex figure of a regular simplex is regular. The next theorem treats the spherical tetrahedron. It does not give the corresponding comparison for the spherical four-simplex.

For independent inward unit normals $u_1,dots,u_n$ in $RR^n$, let $C$ be their Gram matrix. Write $P(C)$ for the probability that a centered Gaussian with covariance $C$ is coordinatewise positive. This is the normalized volume on the sphere of the simplex cut out by the normals. Write $P_(-i)$ for the probability after deleting normal $i$. It is the normalized vertex angle at the vertex opposite facet $i$: all remaining normals already lie in its tangent space. For a regular simplex the off-diagonal entries are a common $r$ between $-1/(n-1)$ and $1$, with endpoints excluded. The full probability increases continuously from zero to $1/2$ as $r$ increases, by the positive Gaussian covariance derivative used in Theorem 11. The deletion probabilities are increasing too.

*Theorem 14.* Among spherical tetrahedra of any fixed normalized volume $0<p<1/2$, the regular one uniquely maximizes the smallest vertex angle, up to isometry.

*Proof.* Let $n=4$, $l_(i j)=arccos C_(i j)$ and let $L_i$ be the sum of the three distances not incident to $i$. Then $P_(-i)=1/2-L_i/(4pi)$ by the three-sign formula. Write $C(t)$ for the regular Gram matrix with distances $t$. For $0<=t<arccos(-1/3)$ minimize $P(C)$ over all positive semidefinite correlation matrices with $L_i<=3t$ for all $i$. Denote the minimum by $f(t)$.

The minimum exists and is continuous. Indeed the positive semidefinite square root varies continuously, and no individual standard Gaussian coordinate has an atom at zero. Compactness gives lower semicontinuity. Mixing a feasible Gram matrix with an arbitrarily small positive proportion of the all-ones matrix strictly decreases every positive distance, so for $t>0$ even slightly smaller budgets approximate the same value. At zero the all-ones matrix is the only choice and remains feasible.

Suppose $t>0$ and $f(t)>0$. No minimizing system has a redundant normal, since its probability would equal one deletion probability, at least $1/2-3t/(4pi)>P(C(t))$. Strictness follows from positive definiteness of $C(t)$. All normals lie in an open hemisphere by positivity. Intersecting their positive rays with a common affine hyperplane therefore gives four points, none in the convex hull of the others. They span linearly at least three dimensions before intersection. In rank three the unique relation has all coefficients nonzero with two of each sign: otherwise a positive dependence or a redundant normal results.

For positive definite $C$ let $D$ be the correlation matrix obtained by normalizing $C^(-1)$ to diagonal one. For complementary pairs $i j,k l$, put $theta_(k l)=arccos D_(k l)$. The Gaussian derivative gives
$ frac(partial P,partial l_(i j))=-frac(theta_(k l),4pi^2). $
Indeed the density at zero of the first pair is $1/(2pi sin l_(i j))$. Given those coordinates zero, the conditional precision of the other pair is the corresponding principal block of $C^(-1)$, so its correlation is $-D_(k l)$ and its positive orthant probability is $theta_(k l)/(2pi)$. Differentiating the cosine cancels the sine.

At a rank-three candidate, increase each cross-sign distance by $epsilon$ and decrease both same-sign distances by $2epsilon$. Each perimeter stays fixed. If $a$ spans the kernel then $a^top C' a>0$: every off-diagonal contribution is positive. Thus for small positive $epsilon$ the matrix is positive definite, by taking the Schur complement on the kernel. Normalizing the adjugate shows $D_(k l) -> "sgn"(a_k a_l)$. Complementation preserves the two kinds of pairs. The derivative of $P$ along the perturbation therefore tends to $-4pi/(4pi^2)=-1/pi$. Continuity and the mean value theorem exclude this minimum.

At an interior matrix the six distances are local coordinates and the four constraints are linear. Decreasing all distances is a strict feasible direction. The multiplier rule gives $theta_(k l)=v_k+v_l$ with nonnegative scaled multipliers $v_i$ of the respective perimeter constraints. The four unit directions with Gram matrix $D$ are independent, so every spherical triangle inequality is strict. Hence $2v_i=theta_(i j)+theta_(i k)-theta_(j k)>0$ for distinct indices. All four perimeters equal $3t$. Adding and subtracting pairs of these equalities gives equal opposite lengths. The permutations interchanging two disjoint pairs preserve $C$, and so preserve $D$. Thus opposite $theta$ values are equal too. Their additive representation forces all four $v_i$ equal, making $D$ regular. Inversion and diagonal normalization recover $C=C(t)$.

We have $f(0)=1/2$, and whenever $f(t)>0$ it equals $P(C(t))$. A first zero before $arccos(-1/3)$ is impossible by continuity. At a fixed volume $P(C(t))$, a tetrahedron with all four angles at least the regular value is consequently a minimizer, hence regular. #h(1fr) $square$

*Proposition 15.* The analogous geometric-mean assertion fails on the sphere in every dimension $n-1>=3$. In fact it fails at every volume whose regular normals have nonnegative correlation.

*Proof.* Fix volume $p$. In a plane put two extreme normals at angles $plus.minus theta/2$ about $e_1$, and all $n-2$ other normals at $e_1$. Set $theta=pi-2pi p$. The full orthant has probability $p$. Deleting either extreme gives probability $1/4+p/2$, while deleting a middle normal leaves probability $p$. This gives the sharp product among coplanar systems: only a unique extreme at either end can contribute a positive increase, and those increases sum to at most $1/2-p$ by adding the two adjacent angular gaps. Their product contribution is largest for equal increases.

Replace the middle normals by $cos(delta)e_1+sin(delta)e_j$ for $3<=j<=n$. Their full system has absolute determinant $sin(theta)sin(delta)^(n-2)$. For arbitrarily small $delta>0$ adjust $theta$ to preserve $p$ exactly: bracket the limiting angle by two nearby angles and use continuity and the strict decrease of the limiting probability. The deletion product thus approaches $p^(n-2)(1/4+p/2)^2$ through genuine simplices.

For regular correlation $0<=r<1$ put $T=Phi(sqrt(r/(1-r)) Z)$ for a standard normal $Z$ with distribution function $Phi$. Conditioning on the common Gaussian factor gives $p=EE T^n$ and regular deletion probability $q=EE T^(n-1)$. The law of $T$ is symmetric about $1/2$. Write $f_a(x)=x^a+(1-x)^a$. For $0<x<1$ and $a=n/2>=2$,
$ 1+f_n(x)-2 f_a(x)=(1-f_a(x))^2-2(x(1-x))^a>0, $
since $1-f_a(x)>=2x(1-x)$. Thus $EE T^(n/2)<1/4+p/2$. Log-convexity gives $q^n<=p^(n-2)(EE T^(n/2))^2$, strictly below the limiting product. For example $r=1/2$ gives uniform $T$, hence $p=1/(n+1)$ and $q=1/n$. The clustered examples have a *smaller* minimum in the limit, and do not contradict Theorem 14 or the Euclidean product bound. #h(1fr) $square$

#heading(numbering: none)[Formal proof coverage]
*Planar and face results.* Lean proves the planar selection bound of Theorem 1′ (`OppositeThirds.planar_sixth`) and both planar constants equal $1/6$ (`selectionConstant_two` and `measureSelectionConstant_two`). It verifies all four cases of Theorem 13 directly from the vertices (`FacetSimplex.explicit_vertices`) and Theorem 13′ for $q/n<=10^(-12)$ (`FacetSimplex.nonobtuse_linear_faces`), including uniqueness.

The Lean sources use the namespace `PachSelection`. Import `PachSelection` for the sharp finite limit and the lower bound for probability measures. The results below also use separate modules; for example, `LogHeadline` gives the two-sided estimate in every positive dimension, `PachConeMinimax` gives the translated-cone formula, and `SurfaceTetrahedron` gives the comparison at fixed spherical volume. We distinguish statements with explicit hypotheses from the proofs that supply or bypass them.

*Theorem 1.* In `LogHeadline`, `LogLift.theorem1_bounds` gives $max(alpha_*,alpha_+)<=c_k<=rho_k$ for every $k>=1$. The lower half, `ExactFloor.lower`, also applies to weighted lists, nonempty finite sets of unequal sizes and arbitrary Borel probability laws. The finite conclusions give interior containment if every original transversal is affinely independent. Otherwise the assertion is about closed simplices. For laws the selected sets are closed. The upper half uses `LogLift.finite_upper`; it does not assert that $rho_k$ is attainable as a selection guarantee.

*Proposition 2 and Theorem 2′.* For the original construction, `projectiveCube_overlap_lt`, `badCube_two_signs_lt` and `exists_good_transversal` prove overlap, integration and the weighted union step. `commonPoint_of_replacements` gives simultaneous affine containment from the entry bounds. For Proposition 2, `frameWeight_floor` gives $d!/d^d$ from Gurvits’ mixed-discriminant inequality with the squarefree coefficient convention. `integral_floorDensity`, `FloorCube.cube_mass` and `badCube_floorDensity_lt` give the chart normalization, Jensen estimate and strict two-sign bound. `weighted_rays_star` proves Proposition 2 under that inequality: `star_anchor` controls all failures together, and `star_hasCommonRay` transports the retained rows to a common ray. `WeightedRays.nonzero` makes nonvanishing explicit.

For Theorem 2′, `exists_balanced_frame` constructs a limiting unit frame and positive product law from unit rows with all transversals nonsingular and positive original probabilities. It proves isotropy and all square-root marginal inequalities at once. `exists_balanced_frame_payment` identifies the adjugate cofactors and averages the replacement cost. `shiftLightEvent_prob_sum_le_euclidean` proves the two-sign probability bound for a fixed injective row map in orthonormal coordinates, including the Jacobian and the exact ball integral. `exists_balanced_frame_light` constructs the charts, proves the determinant identity and combines the estimates for every color and measurable trim with the other shifts fixed. `RowCoordinates.rescale_center` proves the same-sign replacement formula. `shift_l1_bound` and `shift_sum_pos` prove the minimum principle. `shifted_positive_ray` and `commonPoint_of_shifted_cells` give simultaneous containment from the bounds on the shift, its square, the replacement rows and their products with the shift.

For Theorem 2′, `PlusCell.theorem2_prime_cell` gives the uncentered cell and $V>=b^k/(2 e k!)$ for $k>=1$. Fix the other shifts in their cells and the other unit rows. `PlusPerm.theorem2_prime_trimming` bounds the two failure probabilities for the uniform own shift by $2d^(-7)$ and $d^(-8)$. Under Gurvits, `exists_plus_draw` gives one tuple and simultaneous shifts in the frame closure, retaining original mass at least $alpha_+$ per colour. If every original transversal is nonsingular, `weighted_rays_plus_nonzero` uses the same premise to give one nonzero ray for all retained transversals. `theorem2_prime` yields the same fraction for weighted lists, finite sets and Borel laws, including closed-hull containment for degenerate inputs. These uses of `Gurvits` need no external assumption: `ExactFloor.gurvits` proves the coefficient estimate for positive semidefinite trace-one matrices summing to the identity. `ExactFloor.explicit_rays` gives both fractions for weighted lists with every transversal a basis. `alphaStar_limit` and `alphaPlus_limit` give the two normalized limits.

For the examples, `orthonormal_frame_moments` computes $Z$, all replacement moments and the tilted marginals. `radial_identity_optimal` proves fixed-law optimality on the orbit closure under aggregate isotropy. `orthonormal_frame_joint_max` proves maximality over both the orbit closure and all auxiliary laws. `singleton_retention` retains mass $1/d$ on each colour of any nonsingular choice. `minor_original_moments` and `minor_mixed_moments` give the two strict gaps, the latter after mixing with $I/3$ in proportion $3/23$. `minor_basis_frames` realizes both examples by explicit lists of sizes $3,4,4$, with every transversal a basis. For independent Haar frames on the orthogonal group, `haar_transformed_transversals` proves simultaneous nonsingularity for every choice of one column per colour, for each fixed family of invertible linear maps. `haar_normalized_transversals` allows subsequent normalization. For positive definite trace-one matrices, `haar_mixed_frames` applies their square roots to the frames. Squared column lengths are positive probabilities summing to one per colour. The normalized columns have the prescribed second moments, and almost surely every transversal is a basis.

*Theorems 2″ and 2‴.* From the sharp form of Theorem 2, `theorem2_double_prime` gives $alpha_1$ eventually with $C_0=0$, and `selectionConstant_polynomial_remainder` gives the stated consequence for $c_k$. Theorem `theorem2_triple_prime` gives a single sublinear loss and the normalized limit without a volume hypothesis. Both results include weighted rays under the basis hypothesis and closed-hull conclusions for affine lists and laws.

For the density consequences, `LiftBound.density_rate` assumes a coupling up to sign, $ln M=o(d)$ and $M sqrt(d) xi=o(1)$. `inverse_square_mesh` allows $xi=d^(-2)$ when $M=o(d^(3/2))$; `moment_rate` allows that mesh under the directional second-moment bound $c/d$ and $ln M=o(d)$. The deletion allowance is $2/d^3$. These are sufficient conditions on hull volumes, not extra hypotheses on the Borel selection theorem. For compactly supported absolutely continuous laws with lift density at most $M$, `density_selection` gives the obstruction $M rho_k$ and `density_samples` allows arbitrarily small additive error for sufficiently large samples. `LiftBound.Cap.matching_base` constructs examples in joint general position for all sufficiently large dimensions and all sufficiently large color sizes in each such dimension, with lift coupling density at most six at mesh $d^(-2)$, second moments at least $I/(3d)$, obstruction $4 rho_k$ and a matching lower exponential base.

*Theorem 2, sharp form.* For the sharp bound, `pairedDet_capacity` proves the grouped coefficient inequality for arbitrary real rows and positive semidefinite perturbations, including singular pencils. `pairedDet_groupedSlices` supplies all hypotheses of the coefficient induction. In particular `stable_coeff_one_or_zero` approximates linear-coefficient extraction by a difference of two evaluations above the real axis. `disk_limit` propagates zeros along complex lines, also handling specialization to the real boundary. Affinity in the remaining rank-one variables and coefficient signs persist at every step.

`momentPencil_coefficient` identifies the squarefree coefficient with the integral of the squared determinant for independent finite row laws. `determinant_recovery` turns a lower bound on the perturbed determinant into a bound on hull determinants, including the mass cost. `exists_large_row_determinant` proves the fallback directly for subprobabilities from the matrix and trace bounds. `spectral_mixed_prod_le` proves the mixed spectral comparison. `largeProjector_average` gives the overlap at the spectral cutoff. `forcedProjector_mixed_trace_le` bounds the loss from intersecting with the old span’s orthogonal complement. `exists_simultaneous_forced_rows` constructs all $q_0=ceil(ell/64)$ rows of the simultaneous branch from the moment laws. It proves span growth, the residual and projected distance bounds, and at least $q_0 d/2048$ surviving incidences when $2048 q_0<=d$. `ForcedRows.history` recovers the actual positive-weight rows in construction order. `det_gramOn_eq_prod` factors the Gram determinant even for dependent rows. `RowHistory.grams` bounds the selected Gram determinant below by $t^(2 q_0)$ and, for each color $i$, the Gram determinant of the projected good directions by $t^(2 a_i)$, where $t=sqrt(ell/d)/32$ and $a_i$ counts those directions. `ForcedRows.volume_bounds` uses the actual selected span. If $t>0$, $norm(x)<=R$ and $norm(E_i x)<=rho$ throughout a body, each translated fiber has volume at most $kappa_(q_0-a_i) R^(q_0-a_i) kappa_(a_i) (rho/t)^(a_i)$. The same factor times the volume of the orthogonal projection bounds the volume of the body. This includes $a_i=0$.

`exists_regularized_moment` maximizes the regularized log determinant over the convex hull of the rank-one moments of a nonempty compact set. Differentiation along the segment to each atom gives the directional inequality. `thinProjector_norm_le` bounds the projected norm by $sqrt(2 b d)$ at the strict cutoff $b$, even for singular moments. For compact nonempty color sets in the unit ball and $x>=0$, `exists_thin_moments` chooses all optimizers with $b=e^(-x/8)/d$. It proves $R=1+e^(-x)$ and $rho=3 e^(-x/16)$ on every enlargement by the closed ball of radius $e^(-x)$, then gives the fiber and body bounds for each resulting forced history with $t>0$.

With $F>=-d$, `thin_dimension_bounds` proves $x sum_i l_i<=48d^2$, $x m_0<=768 d$ and $x ell<=384 d$ by bounding the actual volumes in the two spectral subspaces and taking the trace of the average projection. For unchanged finite row laws of mass at most one per color, supported on the color sets, with total second moment at most $I_d$ and total trace at least $d-1/32$, `exists_narrow_data` also selects $q=ceil(m_0/64)$ positive-weight rows of distinct narrow colors. Their span has dimension $q$, their Gram determinant is at least $4^(-q)$ and their removed log radii sum to at most $q(2-x/256)$. For $x>=4096$, `exists_narrow_forcing_gain` chooses the optimizers so that if $p=m_0>=d exp(-x/10^9)$, these rows satisfy $ln Delta_0 + F_perp >= F + p x/10^7$. Here `projectedLog` uses the volumes of the orthogonal projections of the enlarged sets onto the complement of the selected span. `ballKappa_ratio_le` and `projection_volume_bounds` prove the required ball ratio and slicing estimate.

`clip_normalization` rescales the weights and bounds the clipped count. `det_gram_eq_top_product` and `clipped_pencil_product` give the normalized determinant estimate. `thinProjector_spec` constructs the spectral projections used by `pencil_nonnarrow_cut` and `pencil_many_large_cut`. `clipped_pencil_gain` cancels the weak prefix against a reserve of small weights when available. `pencil_cutoff_room` and `absorb_pencil_price` pay for the missing rows and the remaining losses. `forced_pencil_capacity` handles both regimes for arbitrary positive weights. Given the almost-complete Gram bound, room for clipping and a bonus covering $3s p$ when $p>=d gamma$, `forced_determinant_bound` proves $M>=exp(F-10d e^(-s/2))$ for the two finite moment laws under the stated mass and covariance conditions.

`exists_forcing_gain` treats the small-$p$, narrow and simultaneous-projection cases together, with a single choice of moment optimizers. `steiner_volume` proves volume preservation on compact convex sets. `simultaneous_steiner_balls` and `exists_steiner_gram` prove the simultaneous comparison and Chen’s determinant estimate for bodies containing zero in their interiors. `exists_retained_gram` extracts the almost-complete minor from an enlarged determinant witness.

`selectionConstant` is the supremum of the fractions guaranteed for every common finite color size. For Theorem 7, `upper_sample` controls the hull of every subset of one sample. `rainbow_corner_frame` and `upper_cone_basis` put all selected hulls into a single translated family. The proof of `tree_det_bound` expands by choices of one outgoing edge or the constant row. The choice determinants are nonnegative by the maximum principle on the segment from the identity. Evaluation at unit weights and replacement of one row give the total mass and each edge marginal $1/d$, avoiding tree enumeration. `coeff_simplex_volume_scaled` and `ballConeVolume_prod_le` supply the volume estimate. `selectionConstant_upper` proves the stated upper bound for every $k>0$.

For the sharp lower bound, `exists_radial_frame` maximizes the weighted geometric mean of the squared transversal determinants using the original product law. `exists_cappedRows` and `CappedRows.masked_moments` supply the retained bodies and their aggregate moment deficit. `enlarged_determinant_bound` completes the projected determinant, and `NormalizedRows.det_lower` cancels the product of volume radii. The subsequent estimates apply to those same rescaled rows, not to a new sampling law.

The formal argument uses a symmetric truncation in place of the shell. Put $b=exp(-d^(-1/8))$ and $L=4 ln d$. In the simplex $sum_j x_j=b$, require $0<=x_j<=b L/d$ for all $d$ coordinates, including the slack coordinate. In the other $k$ coordinates set $z_j=b/d-x_j$. Swapping any coordinate with the slack preserves volume, so the mean is zero. Each cap removes a fraction at most $(1-L/d)^k$, leaving volume at least $b^k/(2 k!)$ eventually. The slack condition gives $sum_j z_j>=-b/d$, the only side needed for the positive ray. `exists_shift_body` proves these facts. `shift_density_entropy` and `centered_shift_scaled` give the conditional laws in `NormalizedRows.light_law`. The radial integral and simultaneous trimming in `weighted_light_retention` retain a common ray. `eventually_trim_schedule` uses the product threshold $d^(-5/4)$, and `cap_schedule` absorbs the losses, including $-k ln b<=d^(7/8)$, in $O(d^(1-nu))$.

`radial_selection` transports strict positivity back from the limiting frame. For degenerate inputs `WeightedRays.weighted` perturbs each homogeneous row of color $i$ by $-t e_i$. Only finitely many values of $t$ are eigenvalues of a transversal matrix. Clearing the height denominators in the barycentric equalities gives closed conditions with compact coefficient witnesses; at $t=0$ every height is one. `eventually_weighted_rays` and `eventually_weighted_guarantees` give the sharp bounds for indexed lists with arbitrary positive probability weights. Neither equal class sizes nor disjointness is required. Uniform weights give `eventually_guarantees`.

For arbitrary Borel probability laws, `exists_finite_grid` gives finite approximations converging uniformly on bounded balls. `exists_image_law` keeps the exact masses of the positive atoms. `exists_common_ball` bounds the resulting common points eventually. Instead of diagonal subsequences, `exists_limit_hull` uses a single ultrafilter for all colors and all neighborhoods. `exists_closed_limit_color` preserves each mass lower bound. `eventually_measure_guarantees` yields closed sets with a common point in every rainbow simplex, including for laws with atoms.

For Theorem 1, `ballKappa_step` uses actual Euclidean ball volumes and `factorial_ball_log_bound` bounds the logarithmic error by a two-dimensional recurrence. `selectionConstant_lower`, `selectionConstant_log_rate` and `selectionConstant_limit` prove the sharp lower bound, quantitative log rate and normalized limit for the finite constant itself. The last two have no geometric hypotheses.

In `PachUnequalSelection`, `sharp_all_classes` gives the same uniform loss $exp(-A d^(1-nu))$ in the numerator for weighted lists, unequal finite sets and Borel probability laws, with $nu=1/16000000000$ and one absolute $A>=0$. In `PachBorelRate`, `measureSelectionConstant_limit` gives the corresponding limit for the worst case over laws. In `SelectionRemainder`, `VolumeRatio.logarithmic_error` shows that both logarithms differ from the same leading term by $o(k/(ln k)^A)$ for every fixed real $A$.

*Lemma 3 through Corollary 5.* In `OrthantWitness`, `lemma3` proves the volume bound and `lemma3_equality` exhibits the sum-norm ball; the latter is not a uniqueness statement. `proposition4_elementary` uses the elementary symmetry fraction. `proposition4` takes `FuLi` as a premise, while `SymmetryPublic` supplies `fu_li` and gives `separated_exact` directly with the binomial ratio $b_d$. `symmetryFactor_lower` gives $(16/27)^d<=b_d$. The finite obstruction and Corollary 5 also follow from the stronger unit-ball estimates, by `finite_obstruction`, `corollary5` and `corollary5_min`.

*Lemma 6 and Theorem 7.* `lemma6` uses one common translation in a nonempty compact convex body. `theorem7` bounds both $c_k$ and the geometric mean by $U_k$ and gives the strict comparison with $sqrt(e) rho_k$; `regularSolidAngle_limit` gives the limiting base. `translated_cone_minimax` identifies $c_k$ with the infimum over tuples of compactly supported absolutely continuous probability laws of the supremum over one labeled nondegenerate simplex and one common apex. `selectionConstant_le_response` gives one inequality. For the converse, `smooth_capture` keeps track of the original indices even at coincident centers, and `ConeFamily.rainbow` works directly with closed cones. Neither extremum is assumed attained.

*Theorem 8.* `exists_polar_sections` constructs the common axis. `PolarComparison.theorem8` assumes the equal-volume simplex–ball comparison in section dimensions at least two. `BallSection.fejes_toth` proves this weak comparison by edge centering. `PolarComparison.fixed_dual_surface` gives the regular maximizer in positive spherical dimension at each prescribed dual spherical volume $0<p<1/2$, with equality precisely up to orthogonal congruence.

*Theorems 9 and 10.* `det_contact_compensation` and `det_contact_compensation_eq_iff` give the normalized determinant estimate and its equality case. The original `ApexSection.apexProduct`, `theorem9` and `selectionConstant_le_regularSolidAngle` take Euclidean Prékopa–Leindler for $k>=2$ and the weak simplex–ball comparison for $k>=3$ as inputs. `ApexGap.concavity` uses the former; `ApexSection.replacement` compares displaced parallel slices, treating intervals directly. The alternate proof uses `LogLift.marginal`, obtained by compact truncation and Brunn–Minkowski, in place of general Prékopa–Leindler. With `BallSection.fejes_toth` this gives `LogLift.theorem10` for every positive dimension and every common apex $p$, with equality exactly for $p=0$ and a regular simplex. Setting $p=0$ gives `LogLift.vertex_mean` and `LogLift.vertex_minimum`. `LogLift.euclidean_surface` expresses both in normalized spherical area. `regularSolidAngle_expectation` gives the exact regular angle formula.

*Theorems 11–13.* `FacetSimplex` uses labeled vertices and outward unit facet normals. Its parameter is $k-1$, so the number of normals is $n=k+1$. `Orthant.plackett` in `PlackettPublic` supplies the Gaussian derivative used in `FacetSimplex.theorem11_global` in `PachThreeGlobal`, including $k=3$. For $n>=5$, `global_stability` and `optimal_coefficient` give the codimension-three stability estimate and the optimal order $n^(-2)$. `local_deficit` and `local_maximin` give strict local maximality up to similarity for $2<=q<=k-1$ in normal Gram coordinates; `vertex_local` transfers it to the labeled vertices.

`orthocentric_faces` identifies a minimizing set of largest parameters for concurrent altitudes, for $2<=q<=k$, including the obtuse case. For the earlier ranges in `theorem13` the additional four-dimensional centroid premise is supplied by `Orthant.grunbaum_four`. `angle_maximin` in `PlackettSimplex` gives the comparison for $4<=q<=n-2$ under any one of the three hypotheses: $q=4$ and $n>=140$; $M<=1/(100 q^4)$; or nonobtuse dihedrals and $k>=400 q^6$. Equality in each comparison characterizes regularity. `four_attainment` treats all simplices in the first range; `growing_maximin`, using the same Gaussian derivative, concerns the admissible class when $1/(n-1)<=1/(100 q^4)$ or $400 q^6<=k$, not all simplices.
*Theorem 14 and Proposition 15.* Here the fixed quantity is the spherical volume itself. `Spherical.maximin_volume` applies `Spherical.theorem14` with the derivative supplied by `Orthant.plackett`. `Spherical.fixed_surface_maximin` gives the unique regular maximizer up to congruence for the least vertex angle of a spherical tetrahedron at every $0<p<1/2$. `Simplex.volume_surface` and `Simplex.angle_surface` identify the Gaussian quantities with spherical volume and tangent-space area.

For the geometric mean, `Spherical.proposition15` gives a strict counterexample for $n>=4$ and regular correlation $0<=r<1$. `prescribed_counterexamples` realizes each $2^(-n)<=p<1/2$ by genuine simplices of exactly that volume. Their deletion product tends to $p^(n-2)(1/4+p/2)^2$ while one angle tends to $p$. `Planar.product` and `Cluster.planar_maximum` bound and attain that product for coplanar systems. They do not assert maximality over all spherical simplices.

#heading(numbering: none)[Methodology and contact]
OpenAI Codex agents developed arguments, searched the literature, drafted the manuscript and wrote the formal proofs. Lean 4 with Mathlib checked the results listed above. Correspondence: Daniel Berlin on GitHub.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[AAKS\] S. Artstein-Avidan, H. Kaplan and M. Sharir. #link("https://arxiv.org/abs/2005.04918")[On radial isotropic position: theory and algorithms].

\[AK\] A. Akopyan and R. Karasev. #link("https://arxiv.org/abs/1505.05263")[Bounding minimal solid angles of polytopes].

\[BDY\] K. Bezdek, A. Deza and Y. Ye. #link("https://www.cas.mcmaster.ca/~deza/fic2013b.pdf")[Selected open problems in discrete geometry and optimization], §1.5, p. 324.

\[BK\] K. J. Böröczky and P. Kalantzopoulos. #link("https://arxiv.org/abs/2002.12239")[Log-Brunn-Minkowski inequality under symmetry].

\[BV\] B. Bukh and A. Vasileuski. #link("https://arxiv.org/abs/2309.10731")[New bounds for the same-type lemma].

\[C\] T. Chen. #link("https://arxiv.org/abs/1606.05208")[On some determinant and matrix inequalities with a geometrical flavour].

\[CQW\] Y. Cao, H. Qi and H. Wang. #link("https://arxiv.org/abs/2612.38618")[The sharp exponent in the second selection lemma].

\[F\] A. Ferudun. #link("https://eulersolve.org/papers/aim-convex-geometry-0019/paper.pdf?v=adb3d7b14ef7")[A geometric-mean proof of the spherical simplex volume-product bound] (2026).

\[FL\] Z. Fu and J. Li. #link("https://arxiv.org/abs/2612.29233")[Rényi entropy increments of weighted log-concave sums and differences].

\[FPS\] J. Fox, J. Pach and A. Suk. #link("https://arxiv.org/abs/1502.01730")[A polynomial regularity lemma for semi-algebraic hypergraphs and its applications in geometry and property testing].

\[G\] L. Gurvits. #link("https://arxiv.org/abs/math/0406420")[Van der Waerden conjecture for mixed discriminants].

\[GL\] L. Gurvits and J. Leake. #link("https://arxiv.org/abs/1804.04351")[Counting Matchings via Capacity Preserving Operators].

\[GMP\] D. Galicer, M. Merzbacher and D. Pinasco. #link("https://arxiv.org/abs/2612.31270")[Sharp Determinant Inequalities and the Schatten Trace Class].

\[Gr\] B. Grünbaum. #link("https://msp.org/pjm/1960/10-4/pjm-v10-n4-p18-s.pdf")[Partitions of mass-distributions and of convex bodies by hyperplanes]. Pacific Journal of Mathematics 10 (1960).

\[GS\] L. Gurvits and A. Samorodnitsky. #link("https://doi.org/10.1145/335305.335311")[A deterministic polynomial-time algorithm for approximating mixed discriminant and mixed volume]. STOC 2000.

\[JLTW\] J. Jin, J. Li, H. Tan and J. Wang. #link("https://arxiv.org/abs/2612.06442")[A proof and some consequences of the spherical cap conjecture].

\[KKPPT\] R. Karasev, J. Kynčl, P. Paták, Z. Patáková and M. Tancer. #link("https://arxiv.org/abs/1403.8147")[Bounds for Pach’s selection theorem and for the minimum solid angle in a simplex].

\[KS\] Z. Kabluchko and P. Schange. #link("https://arxiv.org/abs/2505.05048")[Angles of orthocentric simplices].

\[M\] H. Maehara. #link("https://doi.org/10.5539/jmr.v5n2p79")[On dihedral angles of a simplex]. Journal of Mathematics Research 5 (2013), no. 2.

\[P\] J. Pach. #link("https://arxiv.org/abs/math/9603211")[A Tverberg-type result on multicolored simplices]. Computational Geometry 10 (1998), 71–76.

\[Pr\] A. Prékopa. #link("https://acta.bibl.u-szeged.hu/14411/1/math_034_335-343.pdf")[On logarithmic concave measures and functions]. Acta Sci. Math. 34 (1973), 335–343.

\[TC\] L. Tanganelli Castrillón. #link("https://arxiv.org/abs/2410.12072")[An improved stability result for Grünbaum's inequality].
]
