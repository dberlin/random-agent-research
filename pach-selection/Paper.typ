#set document(title: "Pach’s selection constant and the solid angles of simplices")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let EE = $bb(E)$
#let tr = math.op("tr")
#let conv = math.op("conv")
#align(center)[#text(size: 16pt, weight: "bold")[Pach’s selection constant and the solid angles of simplices]]

*Abstract.* For $k+1$ finite point sets in $RR^k$, Pach’s selection constant is the largest universal fraction of each color one can retain so that all rainbow simplices have a point in common. We prove $c_k=k^(-k/2) exp(O(k))$ by finding a basis with many simultaneous replacements, using a squared determinant weight and integration over projective cubes. The lower bound extends to Borel probability measures. For the upper bound we prove that, among simplices, the regular simplex uniquely maximizes both the smallest solid angle and the geometric mean of all vertex solid angles. The product bound persists when all vertex cones are moved to a common apex anywhere in the unit ball, giving $c_k<=rho_k$, the regular vertex angle. We also prove that a spherical simplex of prescribed polar volume has greatest volume when regular. We obtain the minimum-angle comparison along codimension-three faces and, for orthocentric simplices, in every codimension.

= The selection constant

Put $d=k+1$, where $k>=1$. A transversal of $X_1,dots,X_d subset.eq RR^k$ chooses one point $x_i$ from each $X_i$. Its rainbow simplex is the *closed* convex hull $conv\{x_1,dots,x_d\}$, possibly degenerate. Let $c_k$ be the supremum of the $c$ such that for every $n>=1$ and every choice of $n$-point sets $X_i$, there are $Y_i subset.eq X_i$ with $abs(Y_i)>=c n$ and a single point $p$ in the simplex of every transversal of the $Y_i$. The sets need not be disjoint.

Write $kappa_k=pi^(k/2)/Gamma(1+k/2)$ for the volume of the Euclidean unit ball in $RR^k$. Write $rho_k$ for the normalized solid angle at a vertex of a regular $k$-simplex.

#block(breakable: false)[
*Theorem 1.* As $k$ tends to infinity,
$ c_k = k^(-k/2) exp(O(k)). $
More precisely, for all $k>=1$,
$ alpha_* := frac(e^(-1/96) d!, 2 d^(d+1) kappa_k (2d)^k) <= c_k <= rho_k. $
For nonempty finite sets of arbitrary sizes one can retain at least $alpha_* abs(X_i)$ points of each color. If every original transversal is affinely independent, the common point can be taken in the interior of every retained simplex. For arbitrary Borel probability measures $mu_1,dots,mu_d$ on $RR^k$ there are closed sets $Y_i$ with $mu_i(Y_i)>=alpha_*$ and a point in every closed rainbow simplex of the $Y_i$.
]

Indeed $ln kappa_k=-(k/2) ln k+O(k)$ and $ln(d!)=d ln d+O(d)$ by Stirling's formula, so $ln alpha_*=-(k/2) ln k+O(k)$. The estimate leaves the exponential factor undetermined. We first prove the logarithmic estimate without any extremal angle theorem, then obtain the stated upper bound in Theorem 10.

*Context.* Pach \[P\] proved positive-fraction selection with interior containment for disjoint sets in general position. Fox, Pach and Suk \[FPS, Theorem 1.6\] obtained the lower bound $2^(-O(k^2 log(k+1)))$ for closed simplices with disjoint equal-sized classes in joint general position. Karasev, Kynčl, Paták, Patáková and Tancer \[KKPPT, Theorems 2 and 5\] gave the upper bound $exp(-(1/2-o(1)) k ln k)$ and a version of selection for Borel probability measures. Thus even their upper bound together with the lower bound here gives the limit $-ln(c_k)/(k ln k) -> 1/2$. We prove the upper bound with error $O(k)$ in the logarithm in a later section.

*Extremal angles.* Karasev et al. \[KKPPT, Question 7\] ask whether the regular simplex maximizes the minimum vertex angle. Akopyan and Karasev \[AK, Conjectures 2.1 and 2.2\] relate this to spherical volume under a polar volume constraint. They prove the minimum-angle statement in dimension three and a local result in dimension four. Theorems 8 and 9 below answer both questions in every dimension. Theorem 10 handles a further issue in selection: the common point need not be the center of the ball. None of these comparisons asserts that $c_k=rho_k$.

The distinction between many simplices and a full product of choices matters here. Cao, Qi and Wang \[CQW, §4\] prove a product selection theorem with dimension-dependent constants in their work on the second selection lemma. Their §4.1 also uses a common vector that survives independent replacements of basis vectors. Our quantitative task is to find a basis at which *each* color has enough such replacements. The squared determinant pays for small heights above the spans of the other colors.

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
$ EE [(det D)^2 bold(1)_(F_i) mid B] < 2 alpha_* e^(1/96) kappa_k (2d)^k Delta <= frac(d!, d^(d+1)). $
Strictness also holds if there are no bad rows. Averaging over $B$ and summing over $i$ bounds the total determinant weight of the union strictly below $d! / d^d <= Z$. Hence there is a transversal $D$ with no bad row. Retain in each color the neighbors of its row relative to the other rows of this fixed $D$.

*Simultaneous replacements.* Choose any retained transversal and rescale its rows positively as above, always using the original $D$ for the coordinates. Its new matrix is $(I+E)D$, with $E_(i i)=0$ and $abs(E_(i j))<1/(2d)$ for $i!=j$. The maximum absolute column sum $norm(E)_1$ is less than $1/2$. Write $b=(1,dots,1)$ as a row. The inverse series gives
$ norm(b (I+E)^(-1)-b)_infinity <= frac(norm(E)_1,1-norm(E)_1)<1. $
Thus $b (I+E)^(-1)$ is strictly positive in each coordinate, and multiplying it by the new matrix gives the same nonzero vector $b D$ for every choice. Positive rescalings do not affect these open cones.

This proves the assertion at the maximizing configuration. By openness, the same retained indices and common vector work at a sufficiently close configuration realized by some invertible $T$. Undoing the unit rescalings and multiplying the common vector on the right by $T^(-1)$ proves Proposition 2 for the input lists. #h(1fr) $square$

= From cones to closed simplices

*Finite classes.* Give the points of each finite list arbitrary positive weights of sum one. If all transversals are affinely independent, apply Proposition 2 to the lifts $(x,1)$. The common vector is a strictly positive linear combination of the lifts in each retained transversal. Its last coordinate is therefore positive. Divide by that coordinate to obtain $(p,1)$; the coefficients now sum to one and give strictly positive barycentric coordinates for $p$ in every retained simplex. Uniform weights $1/abs(X_i)$ give the stated size bound without any equality of class sizes.

For arbitrary lists perturb the indexed points by amounts tending to zero so that every transversal becomes affinely independent. This is possible since each forbidden determinant is a nonzero polynomial in the indexed coordinates and there are finitely many. Pass to a subsequence with fixed retained indices. The common points lie in a fixed bounded ball containing all perturbed points, so pass further to a convergent subsequence. Closed simplex containment passes to the limit: for any convergent sequence of vertex tuples and witnesses one can pass to a subsequence of the barycentric coefficients in the compact probability simplex. This yields the required containment for each original retained tuple, but no strictness is asserted in this limit.

*Borel measures.* For each positive integer $j$ choose a Borel map $q_j: RR^k -> RR^k$ of finite range with $q_j(x) -> x$ for all $x$, for example by rounding to mesh $1/j$ inside $[-j,j]^k$ and sending the exterior to zero. Apply the weighted finite result to the image laws of $mu_i$ under $q_j$, omitting zero masses. Write $Y_(i,j)$ for the retained finite sets and $p_j$ for the common point. Thus
$ mu_i(q_j^(-1)(Y_(i,j))) >= alpha_*. $
Use this rounding map. Choose a fixed ball with complement of mass less than $alpha_*$ for each $mu_i$. Its images under all sufficiently late $q_j$ lie in a fixed larger ball. Each $Y_(i,j)$ must meet that larger ball, so the simplex of one such choice per color shows that $p_j$ lies there too.

Pass to a subsequence with $p_j -> p$. By a further diagonal subsequence, for each color and each open ball with rational center and radius the assertion that the ball meets $Y_(i,j)$ is eventually constant. Let $Y_i$ be the closed complement of the union of the basis balls eventually missed by $Y_(i,j)$. If $q_j(x) in Y_(i,j)$ infinitely often along this subsequence, then $x in Y_i$ since $q_j(x) -> x$. Consequently
$ mu_i(Y_i) >= mu_i(limsup_j q_j^(-1)(Y_(i,j))) >= limsup_j mu_i(q_j^(-1)(Y_(i,j))) >= alpha_*. $
Conversely every neighborhood of any $y_i in Y_i$ contains a rational basis ball containing $y_i$ meeting $Y_(i,j)$ for all sufficiently large $j$. Thus we can approximate each chosen $y_i$ by points of $Y_(i,j)$ along the same subsequence for all colors. Passing to the limit in closed simplex containment gives $p in conv\{y_1,dots,y_d\}$ for every such tuple. This finishes the lower bound in Theorem 1. #h(1fr) $square$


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
Stirling's formula with $d=k+1$ proves the asymptotic assertion of Theorem 1. #h(1fr) $square$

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
This gives a direct estimate within a constant factor of the regular angle. We will remove that loss by integrating over the sections that occur in the proof of Lemma 6.

*Angles.* For $z_i$ in the unit ball let $Z$ have rows $z_i-bar(z)$, where $bar(z)$ is the centroid. Appending the column of ones and taking the Gram determinant gives
$ (k! abs(conv\{z_i\}_(i=1)^d))^2=d det(Z^top Z) <= d (d/k)^k, $
since $tr(Z^top Z)<=d$. Apply Lemma 6 with $p=0$ and divide by $kappa_k$.

For comparison take the regular simplex with vertices the coordinate vectors of $RR^d$ in their affine span. The $k$ edges out of one vertex have Gram matrix equal to the identity plus the all-ones matrix, with determinant $d$. For a uniform $R$ on the probability simplex of $k$ coordinates, the squared norm of the edge combination with coefficients $R$ is $1+sum_j R_j^2$. In the nonnegative coefficient orthant, the volume up to coefficient sum $s$ is $s^k/k!$, and the relative coefficients on a slice are uniform by scaling. Integrating to the unit-ball boundary therefore gives
$ rho_k=frac(sqrt(d),k! kappa_k) EE (1+sum_j R_j^2)^(-k/2). $
Here $EE sum_j R_j^2=2/d$: each coordinate has tail $(1-t)^(k-1)$ for $0<t<1$, by simplex scaling. Jensen gives
$ U_k/rho_k <= (1+(k-1)/d^2)^(k/2)<sqrt(e). $

*Selection.* We spell out the passage to a single translated family of cones; compare the corner-region argument of \[KKPPT, Lemmas 13 and 15\]. Sample the colors in the unit ball of $RR^k$. For fixed $k$ and arbitrarily small $epsilon>0$, take $n$ sufficiently large that each empirical probability agrees with normalized volume to within $epsilon$ on intersections of $k$ closed affine halfspaces. The cell argument of the finite obstruction applies verbatim: for a unit normal every slab of width $2 rho$ cuts volume at most $2 rho kappa_(k-1)$, with $kappa_0=1$. We can also require joint general position and that no $k+1$ pairwise disjoint groups of $k$ sampled points have concurrent affine hulls. Indeed, the latter hulls are independent random hyperplanes in general position almost surely; for each fixed grouping, concurrency forces the determinant of their augmented coefficients to vanish, a nontrivial polynomial condition as one may prescribe nonconcurrent hyperplanes.

Suppose a selection of fraction $c>0$ has common point $p$. Take a maximal disjoint family of rainbow facets whose affine hulls contain $p$, using all facets of all selected simplices. There are at most $k$ such facets. Delete their vertices from the selection, losing at most $k$ points per color. For sufficiently large $n$ each class remains nonempty, and now $p$ lies strictly inside every remaining rainbow simplex.

Translate temporarily by $-p$. There are linear functionals $a_i$ strictly positive on all remaining classes other than $i$. To see this, every transversal has the same orientation by the facet argument. Replacing a row by the lift of the origin gives a determinant of that same strict sign, by positivity of its barycentric coefficient. Both statements persist under arbitrary convex combinations within each class, by multilinearity. Thus zero cannot lie in the hull of the union of the classes other than $i$: grouping by color and filling missing colors would put zero on a facet. Strict separation gives $a_i$, which must then be negative on the entire class $i$ by interior containment.

Choose a single transversal $y_1,dots,y_d$ in the translated coordinates, with $sum_i lambda_i y_i=0$ and all $lambda_i>0$. The matrix with entries $lambda_j a_i(y_j)$ has positive off-diagonal entries and row sums zero. It has rank $k$, since deleting any common row and column leaves a strictly diagonally dominant matrix. It has a strictly positive left null vector: add a sufficiently small positive multiple of the matrix to the identity to obtain a strictly positive stochastic matrix. The Cesàro averages of any initial probability row under its powers have a stationary limit point, which is strictly positive. Since the $y_j$ span, rescaling the functionals by these left null coordinates gives $sum_i a_i=0$.

Consequently $x mapsto (a_i(x))_i$ is a linear isomorphism onto the coordinate-sum-zero space. Each class $i$ maps into the cone of vectors with nonnegative coordinates outside $i$. These are exactly the tangent cones generated by $e_j-e_i$ for $j!=i$. Pull back the centered coordinate simplex under this isomorphism and restore the translation. Each selected class therefore lies in $p+T_i$ for a single simplex. These cones are intersections of $k$ halfspaces. Their normalized volumes in the original ball are at least $c-k/n-epsilon$. Lemma 6 and the same ball estimate bound their geometric mean by $U_k$. Let $n$ tend to infinity and $epsilon$ to zero. #h(1fr) $square$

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

The argument does not show that an arbitrary simplex has a face with this simultaneous ray comparison. The unrestricted global comparison in intermediate codimensions $4<=q<=k-1$ is not proved here.

#heading(numbering: none)[Formal proof coverage]
Lean verification is partial. Import `PachSelection`. In this namespace `projectiveCube_overlap_lt` proves the variable-radius overlap bound, and `badCube_two_signs_lt` integrates the two sign classes against a probability measure. `exists_good_transversal` gives the finite weighted union step. `commonPoint_of_replacements` proves common convex-hull membership for every recombination from the entry bounds, undoing positive rescalings and a shared change of coordinates. For independent generators, `exists_polar_sections` proves existence of the common unit axis, the centered transverse simplex and the primal and dual section identities in Theorem 8. `det_contact_compensation` and `det_contact_compensation_eq_iff` give the normalized determinant inequality of Theorem 10 and its equality criterion. The radial normalization of the color classes, the mixed discriminant bound, the integral estimate and construction of good replacements, limiting arguments, the tree identity, volume and angular comparisons, and asymptotics remain to be formalized.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[AAKS\] S. Artstein-Avidan, H. Kaplan and M. Sharir. #link("https://arxiv.org/abs/2005.04918")[On radial isotropic position: theory and algorithms].

\[AK\] A. Akopyan and R. Karasev. #link("https://arxiv.org/abs/1505.05263")[Bounding minimal solid angles of polytopes].

\[BDY\] K. Bezdek, A. Deza and Y. Ye. #link("https://www.cas.mcmaster.ca/~deza/fic2013b.pdf")[Selected open problems in discrete geometry and optimization], §1.5, p. 324.

\[BK\] K. J. Böröczky and P. Kalantzopoulos. #link("https://arxiv.org/abs/2002.12239")[Log-Brunn-Minkowski inequality under symmetry].

\[BV\] B. Bukh and A. Vasileuski. #link("https://arxiv.org/abs/2309.10731")[New bounds for the same-type lemma].

\[CQW\] Y. Cao, H. Qi and H. Wang. #link("https://arxiv.org/abs/2612.38618")[The sharp exponent in the second selection lemma].

\[F\] A. Ferudun. #link("https://eulersolve.org/papers/aim-convex-geometry-0019/paper.pdf?v=adb3d7b14ef7")[A geometric-mean proof of the spherical simplex volume-product bound] (2026).

\[FL\] Z. Fu and J. Li. #link("https://arxiv.org/abs/2612.29233")[Rényi entropy increments of weighted log-concave sums and differences].

\[FPS\] J. Fox, J. Pach and A. Suk. #link("https://arxiv.org/abs/1502.01730")[A polynomial regularity lemma for semi-algebraic hypergraphs and its applications in geometry and property testing].

\[G\] L. Gurvits. #link("https://arxiv.org/abs/math/0406420")[Van der Waerden conjecture for mixed discriminants].

\[GS\] L. Gurvits and A. Samorodnitsky. #link("https://doi.org/10.1145/335305.335311")[A deterministic polynomial-time algorithm for approximating mixed discriminant and mixed volume]. STOC 2000.

\[JLTW\] J. Jin, J. Li, H. Tan and J. Wang. #link("https://arxiv.org/abs/2612.06442")[A proof and some consequences of the spherical cap conjecture].

\[KKPPT\] R. Karasev, J. Kynčl, P. Paták, Z. Patáková and M. Tancer. #link("https://arxiv.org/abs/1403.8147")[Bounds for Pach’s selection theorem and for the minimum solid angle in a simplex].

\[KS\] Z. Kabluchko and P. Schange. #link("https://arxiv.org/abs/2505.05048")[Angles of orthocentric simplices].

\[M\] H. Maehara. #link("https://doi.org/10.5539/jmr.v5n2p79")[On dihedral angles of a simplex]. Journal of Mathematics Research 5 (2013), no. 2.

\[P\] J. Pach. #link("https://arxiv.org/abs/math/9603211")[A Tverberg-type result on multicolored simplices]. Computational Geometry 10 (1998), 71–76.

\[Pr\] A. Prékopa. #link("https://acta.bibl.u-szeged.hu/14411/1/math_034_335-343.pdf")[On logarithmic concave measures and functions]. Acta Sci. Math. 34 (1973), 335–343.
]
