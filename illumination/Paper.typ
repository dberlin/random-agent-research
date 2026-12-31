#set document(title: "Illumination with two extra normal directions", author: "Daniel Berlin")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let interior = math.op("int")
#let conv = math.op("conv")
#let sgn = math.op("sgn")
#let EE = $bb(E)$
#align(center)[#text(size: 16pt, weight: "bold")[Illumination with two extra normal directions]

Daniel Berlin]

*Abstract.* A $d$-polytope whose facet normals lie on at most $d+2$ lines can be illuminated by $2^d$ directions. This includes all $d$-dimensional affine sections of a $(d+2)$-cube. Equality holds exactly for parallelotopes. With at most $d+1$ lines, the illumination number equals the maximum size of a pairwise antipodal set. We allow arbitrarily many additional strips under a common centering and a local incidence condition. For origin-symmetric convex bodies between the coordinate crosspolytope and the cube, we obtain the same $2^d$ bound when each normal cone needs at most two generators beyond the active cube normals. We also treat intersections of the cube with a translate of a symmetric body under related hypotheses. The main difficulty is to perturb the cube directions simultaneously when two supporting functionals vanish at opposite ends of an edge.#footnote[The facet-normal case of Theorem 1 is formalized in Lean under the hypotheses stated below. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/illumination")[github.com/dberlin/random-agent-research/tree/main/illumination].]

= Illumination and cube sections

A convex body is a compact convex set $K subset.eq RR^d$ with nonempty interior, $d>=1$. A direction $-v$ illuminates $x in partial K$ if $x-t v in interior K$ for some $t>0$. Write $I(K)$ for the fewest directions illuminating the whole boundary. We use the outward sign for $v$ throughout. Illumination is invariant under invertible affine maps, with directions transformed by their linear parts. Put $Q=[-1,1]^d$ and $U=conv\{plus.minus e_i:1<=i<=d\}$, where the $e_i$ are the coordinate vectors.

*Theorem 1.* Suppose the facet normals of a $d$-polytope $K$ lie on at most $d+2$ unoriented lines through the origin. Then $I(K)<=2^d$. Equality holds if and only if $K$ is a parallelotope.

In particular the first bound holds for every full-dimensional intersection of a parallelotope with two strips or half-spaces, in any combination. It also holds for every $d$-dimensional affine section of a $(d+2)$-cube: restrict the ambient coordinate inequalities to the affine hull of the section and discard constants. Conversely, the strip coordinates below realize every polytope of Theorem 1 as such a section up to affine equivalence. A cube needs a different open orthant at each corner, so the bound is sharp.

*Context.* Hadwiger \[H\] asked about covering by translates. Gohberg and Markus \[GM\] conjectured that $2^d$ smaller positive homothets always suffice, with equality only for parallelotopes. Boltyanski’s illumination formulation \[B\] is equivalent, as recalled below. Gorodzha \[G\] proves the bound $2^d$ for fractional illumination; Korsky \[K\] gives an integral bound $O(d 2^d)$. Aiger, Har-Peled and Žužić \[AHŽ\] prove the covering bound in dimension three. Ivanov \[I\] treats primitive polytopes, for which dropping any facet inequality leaves an unbounded intersection. Our hypotheses allow, for example, truncations retaining all the original cube facets. Livshyts and Tikhomirov \[LT\] prove strictness for nonparallelotopes sufficiently close to a cube. Pullagurla \[P\] studies line projections onto parallelotopes, and Schejter \[S\] studies prescribed cube corners, among other conditions. We impose neither a distance bound nor a projection hypothesis. For the use of maximum-determinant coordinates in this problem see also Prymak \[Pr, §§2–3\].

*Uniform covering.* Given finitely many illuminating directions, the sets $interior K+t v$ for these vectors and $t>0$ cover $K$, including its interior. Choose a finite subcover. The least selected step works for every point with one of the same vectors, since the segment from a point of $K$ to an interior point is interior except possibly at its start. Translate so $0 in interior K$. The increasing open sets $lambda interior K$, $0<lambda<1$, exhaust $interior K$; compactness applied to their translates by the common step times the vectors gives a single $lambda<1$. Conversely, if $x in partial K$ lies in $w+lambda K$, then $x-w in interior K$, so $-w$ illuminates it. This proves the covering assertion for all our bounds.

= From strips to corners

*Normalization.* On each normal line take a functional $f$ scaled to have range $[m_f-1,m_f+1]$ on $K$. Intersecting the strips $abs(f-m_f)<=1$ recovers $K$: each facet inequality occurs and the other inequalities are valid on $K$. The rows span by boundedness. Thus the map with components $f-m_f$ embeds $K$ as the intersection of its ambient affine image of $RR^d$ with a cube (pad by zero coordinates if necessary).

Choose $d$ rows of largest absolute determinant and use their centered values as affine coordinates. The remaining constraints on $Q$ are $abs(A(z))<=1$ with $A(z)=a dot z-alpha$, and similarly for $B,b,beta$, etc. Replacing one or two chosen rows and dividing determinants gives
$ abs(a_i)<=1, quad abs(a_i b_j-a_j b_i)<=1 quad (i!=j) $
for all rows and all pairs, even after arbitrary sign changes of the rows. We will use this observation also for more than two extra strips.

For two extra strips there is $p in K$ with $A(p)=B(p)=0$. The convex compact image $(A,B)(K)$ meets all four sides of the square. If it missed zero, strict separation would give $u s+v t>0$ throughout the image. For $abs(u)>=abs(v)$ this excludes the side $s=-sgn(u)$; otherwise use $t=-sgn(v)$. For one strip use a point at its middle level, and for none take $p=0$. The point $p$ need not be interior.

For $x in Q$ write $F(x)$ for its smallest box face: fix precisely the coordinates with $abs(x_i)=1$. A vector with the strict coordinate signs of a corner of $F(x)$ pairs positively with every active box normal at $x$. To treat a strip active at $x$, orient it so $A(x)=1$; we need $a dot v>0$. Strict pairing with all active rows suffices, since a small step along $-v$ makes their inequalities strict and preserves the finitely many inactive inequalities.

*Lemma 2 (rounding two rows).* Let $A,B$ be affine functions with $norm(a)_infinity,norm(b)_infinity<=1$ on a box face $F$ of $Q$, and suppose some point of $F$ has both values at least one. Either a corner of $F$ has both values positive or an edge has endpoint pairs $(2,0)$ and $(0,2)$. In the latter case, if no corner works, every point with both values at least one has both equal to one.

*Proof.* Maximize $B$ on $F inter \{A>=1\}$ at a vertex $y$. Two coordinates strictly between the endpoints would permit a nonzero two-sided variation preserving $A$, so there is at most one. If $y$ is not a corner, round that coordinate to its nearer endpoint. Each loss is less than one except possibly when the coordinate is zero. At this midpoint both endpoints have nonnegative values. If neither works, each row vanishes at one endpoint and they vanish at opposite ends. The slope bounds force both midpoint values to be one and the slopes to be opposite units. Thus the constrained maximum of $B$ is one; interchanging the rows gives the last assertion. #h(1fr) $square$

*Theorem 3 (sparse strips).* Let $K$ be a convex body obtained from $Q$ by finitely many extra strips satisfying the coefficient and minor bounds above. Suppose some $p in Q$ centers all extra strips, that is, $A(p)=0$ for each. If at most two extra strips are active at any point of $K$, then $I(K)<=2^d$.

It suffices to check the incidence condition at vertices: any three simultaneous equalities define a nonempty face if they occur at all. For a centrally symmetric polytope in the normalized coordinates the center is zero and the centering condition is automatic.

*Proof.* Start with $v_sigma=sigma-p$ for each corner $sigma$ of $Q$. Its coordinate signs agree weakly with $sigma$ and $a dot v_sigma=A(sigma)$. Preserve every strict sign in these tests, including both orientations. For $x in partial K$ use corners of $F(x)$. With no active extra strip any such corner works after making the coordinate signs strict. With one, maximize the oriented row on the face at a corner, obtaining at least one. With two, use Lemma 2. It remains to resolve its exceptional edges.

The exceptional midpoint $y$ belongs to $K$: on $[x,y]$ both oriented rows equal one, and first contact with any other strip boundary would give three active strips. For every such edge and signed pair arising from a feasible point, choose an endpoint $sigma$ with $sigma_i!=p_i$, where $i$ is the edge coordinate. After interchanging rows if necessary,
$ A(sigma)=2, quad B(sigma)=0, quad a_i sigma_i=1, quad b_i sigma_i=-1. $
At this endpoint request $b dot v_sigma>0$, recording the coordinate $i$. These data range over a finite set of edges and signed pairs.

Fix a corner $sigma$, and let $J$ consist of all coordinates recorded there. For any one request as above and every $j in J$, the midpoint $sigma-sigma_j e_j$ belongs to $K$. Hence $2-a_j sigma_j<=1$ and $a_j sigma_j=1$. For $j!=i$ the minor bound gives
$ abs(1+b_j sigma_j)=abs((a_i b_j-a_j b_i)sigma_i sigma_j)<=1. $
Thus $b_j sigma_j<=0$ for all $j in J$, with equality to $-1$ at $i$. Replace $v_sigma$ by
$ sigma-p-epsilon sum_(j in J) sigma_j e_j. $
Every requested pairing is now at least $epsilon$. Each changed coordinate previously had the strict sign of $sigma_j$, so a sufficiently small $epsilon>0$ preserves all previously strict coordinate and row signs. Finally add $eta sigma_j$ in each still zero coordinate, taking $eta>0$ small enough to preserve every strict row sign, including all requests. Both choices exist by finiteness and continuity. This gives one vector per corner, independent of $x$, illuminating by its negative as required. #h(1fr) $square$

= Strictness for polytopes

== At most one extra line

*Proof of Theorem 1, first cases.* The normalization and Theorem 3 give the first assertion. With no extra strip the body is a parallelotope. With one, if $K!=Q$, orient $A$ so $max_Q A>1$ and omit a maximizing corner $sigma$. At each neighbor $tau$ of $sigma$ we have $A(tau)>=A(sigma)-2> -1$. Replace its vector by one of strict signs $tau$ pairing positively with $a$: some nonzero coefficient still has its maximizing sign since the extra row is not an axis, and we can make this coordinate dominate. Retain all other vectors from Theorem 3.

If $A(x)=-1$, a minimizing corner of $F(x)$ has value at most $-1$ and was untouched. If $A(x)=1$, take a maximizing corner of $F(x)$. If retained it still gives positive pairing; if omitted, $x!=sigma$ so the face contains a neighbor of $sigma$, which works instead. With only box constraints active the face likewise has a retained corner. This saves one direction. #h(1fr) $square$

== Two extra lines

We finish the strict assertion of Theorem 1. Use only lines of actual facets, not padding. If there are two extra rows $A,B$, both are nonaxis. Put $M_A=max_Q abs(A)=norm(a)_1+abs(alpha)$ and likewise for $B$. We have $M_A>1$: at a relative interior point of a facet supplied by this line, the other lines have strict inequalities, so a small move out through the facet violates this strip while staying in $Q$. Also $norm(a)_1>=1+abs(alpha)$ since both levels are attained on $K$. The same facts hold for $B$.

Call $A$ dominant at $i$ if $2 abs(a_i)>=M_A$, or equivalently $abs(a_i)>=abs(alpha)+sum_(k!=i) abs(a_k)$. On orienting $a_i>0$, the contribution off $i$, including the offset, has magnitude at most $a_i<=1$. Thus at a corner $lambda$ we have $lambda_i A(lambda)>=0$, and $A(x)=rho in \{plus.minus 1\}$ implies $rho x_i>=0$. We include ties in dominance.

*Neither dominant.* Interchange the rows so $M=M_A>=M_B$. Orient $A$ and choose a corner $sigma$ with $A(sigma)=M$. Every neighbor has positive $A$. Remove its light $v_sigma$ from the family of Theorem 3. Consider any point $x$ served by this light in that proof. Its face $F(x)$ contains $sigma$ and has a nonempty set $J$ of free coordinates, since $sigma in.not K$. The only possible active orientation of $A$ is positive. If $B$ is inactive any neighbor in the face works. Otherwise let $C=plus.minus B$ be active, $C(x)=1$, and put $m=C(sigma)>=0$ by sign preservation.

If all these neighbors had $C<=0$, we would have $2 c_j sigma_j>=m$ for all $j in J$. Hence $sigma$ maximizes $C$ on the face and $m>=1$. With $r_j=1-sigma_j x_j>0$, we get $m-1=sum_(j in J)c_j sigma_j r_j >= (m/2) sum_(j in J) r_j$. Nondominance gives
$ M-A(x)=sum_(j in J) a_j sigma_j r_j < (M/2) sum_(j in J) r_j <= M(m-1)/m <= M-1, $
contrary to $A(x)<=1$. A neighbor therefore serves $x$. This proof used only that $A$ is nondominant and $M_A>=M_B$, not that $B$ is nondominant.

*Exactly one dominant.* Say $B$ is dominant at $i$. By the preceding argument we may assume $M_A<M_B<=2$, so in particular $abs(a_i)<1$. Orient $A$ so its absolute maximum is attained positively, and reflect coordinates so a maximizing corner $sigma$ is all positive. Thus $a_k>=0$ for all $k$, and $A>0$ at every neighbor. Orient $b_i>0$.

At every corner $lambda$ choose a vector with strict coordinate signs $lambda$, with $b$-pairing of sign $lambda_i$, preserving any nonzero sign of $A(lambda)$. Start from $lambda-p$, add $epsilon lambda_i e_i$ if needed to settle the $b$-pairing, then a still smaller positive multiple of $lambda$.

These directions suffice before deletion. If $B$ is inactive use an incident corner maximizing the active orientation of $A$, if any. If $B(x)=rho=plus.minus 1$, impose $lambda_i=rho$, allowed by dominance. When $C=s A$ is active with $C(x)=1$, maximize it on that restricted face. Setting $x_i=rho$ loses at most $abs(a_i)(1-rho x_i)<=abs(a_i)<1$, so the maximum is positive.

Now omit $sigma$. If a point it served has a free coordinate other than $i$, flip that coordinate: the neighbor still has positive $A$ and the same $b$-sign. Otherwise the face is the $i$-edge, with other endpoint $tau=sigma-2e_i$. This works unless $B(x)=1$. If this exception occurs, $B(sigma)>1$, $x_i>=0$ and for $z=sigma-e_i$ we have $A(z)<=A(x)<=1$ and $a_i>0$. Change the vector at $tau$ to pair positively with both rows. Indeed some $b_k>0$ off $i$: otherwise $B(sigma)=2b_i-norm(b)_1-beta<=1$. Some $a_l>0$ off $i$ as well. Take a large positive $k$-component, all others off $i$ positive, and a sufficiently small negative $i$-component.

Only points $y$ previously served by $tau$ with $B(y)=-1$ can lose service. Then $y_i<=0$. Since $B(tau)=B(sigma)-2b_i> -1$, another coordinate $k!=i$ is free on $F(y)$. Flip $tau$ at $k$ for a negative $b$-pairing. If $A$ is active it must have $A(y)=1$ since $A(tau)>0$. Then $1=A(y)<=A(z)<=1$ forces $a_k=0$, so the new corner also has positive $A$. This completes the mixed case.

*Both dominant.* Choose dominant indices $i,j$ for $A,B$, respectively, with $a_i,b_j>0$. Coordinates absent from both rows split off interval factors and may be removed. Indeed product families illuminate products, by taking the smaller step, and an interval costs two. This preserves strictness and all row conditions. In dimension two use Levi's planar theorem \[L\]: a nonparallelogram needs at most three directions. We may thus suppose the remaining dimension is at least three.

If $i=j$, projection along this axis gives the whole smaller cube since each fiber contains zero. A point fiber must be $\{0\}$ with the two rows active from opposite sides, so at height zero $A=1,B=-1$ or conversely. This forces every nonzero off-axis coefficient to attain its signed maximum or minimum. Consequently such fibers occur only at corners of the base, at most one per sign choice and opposite if both occur. They are not neighbors.

Here is the line-projection argument of \[P, part C\] in this setting. At each noncollapsed base corner $w$ take two outward vectors with base component $w$ and height components $plus.minus T$ for large $T$. They work over any base point whose minimal face contains $w$ and whose fiber has positive length: at a given point all active rows involving the height have the same slope sign, or the fiber would collapse. One $T$ works by finiteness. Supply each collapsed corner with one direction into the interior. Every positive-dimensional base face has a noncollapsed corner. If no fiber collapses, the shortest fiber occurs at a corner by concavity of fiber length. Constant length would make the convex lower and concave upper endpoint functions affine, giving a parallelotope. Otherwise shrink a longer fiber towards an interior point until it has the shortest length. It is now interior and a translate of the shortest corner fiber. The translation supplies one direction replacing that corner's pair, since every positive-dimensional base face has another corner.

Suppose $i!=j$. If $a_j=0$, project along $j$. The base is the cube cut by $A$, since height zero satisfies $B$. All fibers have positive length: the interval from $B$ contains zero and has length $2/b_j>=2$ before intersection with $[-1,1]$. The one-strip argument applies downstairs: the row is nonaxis, has full range on the base and $M_A>1$, and obeys the unit coefficient bound. Lift each direction by the two steep components as above. The case $b_i=0$ is symmetric.

Finally suppose $a_j b_i!=0$. The two planar rows on coordinates $(i,j)$ are nonaxis and nonparallel. Parallelism would force $abs(a_i)=abs(a_j)$ and $abs(b_i)=abs(b_j)$ by dominance, leaving no other coefficients or offsets and contradicting distinct lines. At every remaining cube corner $w$, the planar slice is a polygon containing zero in its interior: the residual contributions are bounded by $a_i-abs(a_j)<1$ and $b_j-abs(b_i)<1$. If a slice is a parallelogram, it is the intersection of two full strips from the four distinct planar lines. Its area is four divided by the absolute determinant of the two rows, hence at least four by our minor and coefficient bounds. Containment in the square forces equality with the square. Choose a corner $w$ whose slice is not the square, possible since some cube corner violates $A$. Illuminate this polygon by three directions by Levi's theorem. Add small outward components $epsilon w$ to their outward vectors. All strict planar tests persist by finiteness of the rows and vectors, and the remaining box tests hold.

If both dominance comparisons between the planar coefficients are equalities, the body is a product of this polygon and the remaining cube, proving the claim. Otherwise choose $t>0$ with $t a_i>abs(a_j)$ and $b_j>t abs(b_i)$. At each other base corner $w'$ use the four outward vectors $(plus.minus t,plus.minus 1,epsilon w')$. For sufficiently small $epsilon>0$ their $a$- and $b$-pairings have the signs of the first and second components respectively. At any point not above $w$, choose $w'!=w$ in the minimal face of its base projection. Choose the two signs to satisfy the active box and strip tests; these agree by dominance. We used $3+4(2^(d-2)-1)=2^d-1$ directions. #h(1fr) $square$

*Sharpness within the two-extra-line class.* For $d>=3$ remove a neighborhood of just the all-positive corner of $Q$. In deficit coordinates $z_i=1-x_i$ impose
$ sum_i z_i>=1, quad z_1+sum_i z_i>=3/2. $
Both cuts give facets: take $(z_1,sum_i z_i)=(3/4,1)$ or $(1/4,5/4)$ and distribute the remaining sum equally. Every original cube facet persists, for example near its center. All other $2^d-1$ corners remain, pairwise antipodal, so the strict bound is attained with exactly $d+2$ lines. In particular these are not belt bodies: their illumination number exceeds the nonparallelotope belt bound $3 dot 2^(d-2)$ of \[BM, pp. 314–315\].

== An exact formula with one missing line

Suppose each vertex of a polytope with $m$ normal lines meets facets on at least $m-1$ lines, automatic for $m<=d+1$. Then $I(K)$ equals both the maximum size of a pairwise antipodal set and the fractional illumination number (minimum total mass of directions assigning mass at least one to the lights of each point).

It suffices to illuminate the vertices: each point lies on a face whose vertices have all its active constraints. Perturb directions to avoid zero pairings with any normal line, preserving all strict tests. Each realizable sign string illuminates precisely those vertices whose prescribed signs it extends. Each vertex accepts one string or two differing in one bit. Take one light for every distinct forced singleton, discarding all requirements they meet. The remaining pairs form edges in a bipartite graph by parity, so by König's theorem their minimum vertex cover has the size of a maximum matching. The matched requirements and one vertex for each forced singleton give as many vertices as the cover uses lights, with disjoint acceptable sets.

Two distinct points admit no common direction exactly when they lie on opposite parallel supports. Indeed, a shared step puts their difference in the interior of $K-K$; conversely every interior difference is a difference of interior points (shrink a slightly enlarged difference towards a common interior point), giving a shared translation. A boundary difference has a supporting functional witnessing antipodality. Thus our selected vertices are pairwise antipodal, since a common light could have been perturbed to a generic one. Any fractional illumination has mass at least their number, proving both equalities. This argument need not extend to two missing lines; compare the distinction between antipodality and illumination in \[W, Example 7.2\].

== A limit of rounding

*Three active rows.* Cut the five-dimensional cube by $abs((M z)_j)<=1$ for the three rows of
$ M=mat(1,0,2/9,2/9,2/9; 0,1,2/9,2/9,2/9; -1,-1,5/9,5/9,5/9). $
All square minors have modulus at most one: repeated columns give zero, the two-column minors have magnitudes among $0,2/9,7/9,1$, and the first three columns have determinant one. Thus the box rows maximize the absolute determinant even among all defining rows. The unit vectors witness tight box bounds, and at $x=(1/3,1/3,1,1,1)$ all extra rows equal one. At a corner of $F(x)$, nonnegativity of the first two forces both free signs positive, giving $-1/3$ for the third. Even weak corner rounding fails here; this is not a lower bound against other directions.

= Normal cones and shifted intersections

For $z$ in a body $M$ let $N_M(z)=\{r:r dot (y-z)<=0 " for all " y in M\}$. Call the normals $plus.minus e_i$ of $Q$ *box normals*, active where their value is one. For $0 in interior M$ put $M^circle=\{r:r dot y<=1 " for all " y in M\}$.

*Theorem 4.* Each of the following bodies satisfies $I(K)<=2^d$.

+ $K=-K$, $U subset.eq K subset.eq Q$, and at each boundary point the normal cone is generated by the active box normals and at most two further rays. Equivalently, each proper exposed face of $K^circle$ has at most two extreme points other than box normals.
+ $K=Q inter (p+L)$, where $p in interior Q$ and $L=-L$ is a convex body containing $U$. At every point of $partial L inter (Q-p)$ and at each $e_i in partial L$, the normal cone of $L$ has at most two extreme rays.

The sandwich in part 1 is available for any symmetric body centered at zero: choose maximum-determinant rows in its compact polar as coordinates. Every polar row then has coefficients bounded by one by single-row exchange, giving the inner inclusion by separation; the chosen rows give the outer one. The restriction on normal cones in these coordinates is additional.

*Normal tests.* For $0 in interior M$ the polar is compact and every nonzero normal at $z in partial M$ has strictly positive value there. Normalizing this value to one identifies the extreme rays with the extreme points of the exposed face
$ R(z)=\{r in M^circle:r dot z=1\}. $
Every proper exposed face arises this way, by rescaling the exposing vector and using $(M^circle)^circle=M$ (separation). A compact convex set is the convex hull of its extreme points: induct on affine dimension, taking a supporting face at a relative boundary point and writing a relative interior point on a chord between boundary points. These facts prove the equivalence in part 1. Also, $-v$ illuminates $z$ exactly when $r dot v>0$ on all extreme points of $R(z)$. Necessity follows by testing an interior step. For sufficiency, if the ray $z-t v$, $t>0$, misses $interior M$, separation gives a nonzero normal at $z$ with nonpositive pairing, a contradiction.

For example, part 2 allows $L=L_1 inter L_2$ for two smooth origin-symmetric bodies containing $U$. Indeed $L^circle=conv(L_1^circle union L_2^circle)$ by polarity (the hull is compact, consisting of segments joining the two compact convex sets). Each polar contributes at most one point at level one at any $z in L$, by uniqueness of the supporting hyperplane. Likewise $Q inter L$ satisfies part 1, since the polar of $Q$ contributes only box extremes. Already cutting $Q$ by a Euclidean ball of radius strictly between one and $sqrt(d)$ gives nonpolyhedral examples for $d>=2$.

= A simultaneous perturbation for Theorem 4

In part 1 set $M=K$, $p=0$; in part 2 set $M=L$. Thus $K=Q inter (p+M)$ in both cases. At $x in partial K$ test the active box normals and the extreme points of $R(x-p)$, deleting box normals from this latter list only in part 1. The remaining list has at most two rows. Positive pairings suffice by the normal tests, taking a common small step into both bodies. Write $A(y)=a dot (y-p)$ for a row $a in M^circle$, and similarly for $B$. All coefficients have modulus at most one since $U subset.eq M$.

== Finite data for all corners

At each $e_i$ form the same list from $R(e_i)$ (empty at an interior point). If it has two members, record their unordered pair $P_i$ of unoriented lines. They are distinct since both rows have coordinate $i$ equal to one. For each distinct pair $P$ choose once and for all ordered representatives $r_P,s_P$ on the polar boundary. Symmetry permits either sign. Choose $u$ off the finitely many hyperplanes orthogonal to these representatives. At a recorded coordinate with $P=P_i$ put
$ q_i=sgn((r_P)_i (s_P)_i (r_P dot u)(s_P dot u)), quad t_i=cases(theta (r_P)_i & "if " q_i=-1, 0 & "if " q_i=1). $
Else put $q_i=1,t_i=0$. Call $i$ flipping if $q_i=-1$. Choose $theta$ so that at every flipping $k$, $-tanh(t_k)$ is neither extremum of coordinate $k$ on any nonempty set
$ K inter G inter \{y:A(y)=B(y)=1\}, $ <slices>
where $G$ is any box face and $a,b$ are the two representatives of any recorded pair, in either order and with arbitrary signs. There are finitely many choices, and $t_k=plus.minus theta$, so only finitely many parameters are excluded.

For each corner set
$ w(sigma)=exp(t dot sigma) product_(i:q_i=-1) sigma_i, quad v_sigma=sigma-p+delta w(sigma)u. $
We claim that every sufficiently small $delta>0$ works. The coordinate signs are strict for such $delta$ since $p in interior Q$. The perturbation of any row evaluation is uniformly $O(delta)$ by compactness. In particular a single extra row can always be handled by maximizing on the box face as before.

== Geometry of a limiting failure

Otherwise take $delta_n$ decreasing to zero with unilluminated points $x_n in partial K$. Pass to a subsequence with $x_n->x$ and $F(x_n)=F$ fixed. At each point there must be two extra rows $a^((n)),b^((n))$; by compactness pass to limits $a,b in M^circle$. Denote their affine evaluations by $A_n,B_n$ and $A,B$, respectively. We have $A(x)=B(x)=1$. No corner of $F$ has both limiting values positive, since strict positivity would persist.

In fact $max_F (A+B)=2$. By Lemma 2, $(A,B)(F)$ misses $(1,1)+(0,infinity)^2$. Separation gives weights $lambda,mu>=0$, not both zero, for which $lambda A+mu B$ is maximized at $(A,B)=(1,1)$: nonnegativity follows from the unbounded positive quadrant and equality from $x$. Lemma 2 gives an edge midpoint with these values and opposite unit slopes. The weighted sum is maximal at the midpoint, so its slope vanishes and $lambda=mu$.

Let $F_0$ be the maximizing face of $A+B$ on $F$ and $F'=F(x) subset.eq F_0$. On either face $A+B=2$, and no corner has $0<A<2$. There is an edge crossing $A=1$: the value at $x$ is one, so join minimizing and maximizing corners by an edge path. Every such edge has endpoint values zero and two by the slope bound. Every free coordinate has $abs(a_i) in \{0,1\}$: flipping a different coordinate with slope of intermediate magnitude at both ends of a crossing edge would put one value strictly between zero and two. Also $b_i=-a_i$ on the free coordinates. The vertices of
$ S_0=F_0 inter \{A=1\}, quad S'=F' inter \{A=1\} $
are precisely the crossing edge midpoints of the respective faces. Indeed two interior coordinates permit a two-sided variation preserving $A$, corners are excluded, and each crossing cuts its edge in a unique point. In particular $S'$ is a face of $S_0$.

Partition the free coordinates of $F'$ into $H$ with $abs(a_i)=1$ and $Z$ with $a_i=0$. We have $H!=emptyset$. For each $i in H$, the polar points $a_i a$ and $-a_i b$ belong to $R(e_i)$ and take opposite values $plus.minus 1$ at $x-p$. Consequently their representations by extreme points of $R(e_i)$ use disjoint nonempty sets, since all evaluations lie in $[-1,1]$. In part 1 the only possible box extreme there is $e_i$, which cannot occur in either representation because $abs(x_i)<1$. In part 2 nothing is deleted. Thus the two points are exactly the two listed extremes. This argument does not assume that limits of extreme points are extreme.

In particular every $i in H$ records the same pair of lines of $a,b$. Substitution gives
$ q_i=-sgn((a dot u)(b dot u)) quad (i in H), $
and on $H$ the $t_i$ are a common multiple of the $a_i$, possibly zero. The latter uses the fixed order of representatives and $b_i=-a_i$ on $H$.

== Controlling motion off the limiting face

Put $h_n=2-A(x_n)-B(x_n)$. Both deficits $1-A(x_n)$ and $1-B(x_n)$ are nonnegative since $x_n in K$. There is $z_n in S_0$ with $norm(z_n-x_n)=O(h_n)$. Indeed, move each free coordinate of $F$ having nonzero slope in $A+B$ to its maximizing endpoint. The total loss from the maximum before moving is $h_n$, so each displacement is at most $h_n$ divided by the corresponding absolute slope. This gives a point of $F_0$. Correct $A$ to one by moving one coordinate of $H$ by $O(h_n)$; it tends to an interior coordinate of $x$, and $A+B$ is constant along it. We need not project all the way to $F'$. Now $A_n(x_n)=B_n(x_n)=1$ and the rows converge, so
$ A_n(z_n)-1=1-A(x_n)+o(h_n), quad B_n(z_n)-1=1-B(x_n)+o(h_n), $
with zero errors when $h_n=0$. For example the first error is $(a^((n))-a) dot (z_n-x_n)$.

For each vertex $y$ of $S_0$ let $sigma_A,sigma_B$ be the endpoints of its crossing edge where $A,B$ respectively vanish, and $i$ the edge coordinate. At $sigma_A$ the other limiting value is two. Since the corner is in $F$, failure forces the perturbed first pairing to be nonpositive, and conversely at $sigma_B$. Thus for all large $n$, simultaneously on all these vertices,
$ A_n(y)-1+(1-abs(a_i^((n))))+delta_n w(sigma_A) a^((n)) dot u &<=0, \
  B_n(y)-1+(1-abs(b_i^((n))))+delta_n w(sigma_B) b^((n)) dot u &<=0. $
Indeed the edge slopes have stabilized in sign. The parentheses are nonnegative. By convexity both $A_n-1$ and $B_n-1$ are bounded above by $O(delta_n)$ throughout $S_0$. At $z_n$ their sum is $h_n+o(h_n)$, so $h_n=O(delta_n)$; the two displayed deficit identities now bound each value there below by $-o(delta_n)$.

Take *any* probability law on the vertices of $S'$ of mean $x$. It is a limit of laws on the vertices of $S_0$ with means $z_n$. Indeed choose $epsilon_n>0$ tending to zero with $norm(z_n-x)/epsilon_n->0$. Then $x+(z_n-x)/epsilon_n in S_0$ eventually: each defining inequality active at $x$ holds along that ray, and the finitely many others have slack. Mix a vertex representation of this point into the given law with mass $epsilon_n$. Average the endpoint inequalities using the resulting laws, drop the nonnegative parentheses and divide by $delta_n$. The lower bounds at $z_n$ give in the limit
$ EE[w(sigma_A) a dot u]<=0, quad EE[w(sigma_B) b dot u]<=0. $

== Parity and the final tie

On a vertex $y$ of $S'$ write $zeta=y_Z in \{plus.minus 1\}^Z$. Its edge coordinate belongs to $H$. The endpoints $sigma_A$ have a fixed sum $sum_(i in H) a_i sigma_i$ since $A=0$ there; the sum for $sigma_B$ is larger by two. On each of these two layers the exponential factor from $H$ is constant because $t_i$ is proportional to $a_i$ there. The sign factor from $H$ is constant as well: either none flip or all flip, and the number of negative $a_i sigma_i$ is fixed on a layer. Between layers the sign ratio is the common $q_i$ on $H$. Hence
$ w(sigma_A) a dot u=C g(zeta), quad w(sigma_B) b dot u=D g(zeta), quad g(zeta)=product_(k in Z:q_k=-1) zeta_k exp(t_k zeta_k), $
where $C,D$ are nonzero constants of opposite signs by the formula for $q_i$. The two expectation bounds force $EE g=0$ for every vertex law of mean $x$. This includes every sign law on $Z$ of mean $x_Z$: the slice $S'$ is a product with this cube, so take an independent vertex representation on the other factor.

No flipping coordinate in $Z$ would give $g=1$. Two or more are impossible too. Start with the independent signs of means $x_Z$, a full-support law since $abs(x_k)<1$ on $Z$. Fix all signs but two flipping ones. Add a small mass to the two equal-sign configurations and subtract the same mass from the two unequal ones. This preserves all means but changes the expectation: the difference per unit mass is the product of the other factors times $(exp(t_i)+exp(-t_i))(exp(t_j)+exp(-t_j))!=0$ for the two chosen indices. So exactly one $k in Z$ flips, and
$ g(zeta)=sinh(t_k)+zeta_k cosh(t_k), quad x_k=-tanh(t_k). $

Finally $x$ lies in the relative interior of $S'$ since it is interior in every free coordinate of $F'$. Choose a vertex law of mean $x$ giving positive mass to every vertex of $S'$: mix in a small uniform part, correcting the remaining mean within the slice. Use its approximating laws on $S_0$ above. On every vertex of $S_0$ the quantity
$ -frac(A_n(y)-1,delta_n)-w(sigma_A) a^((n)) dot u $
is nonnegative by the endpoint inequalities. Its expectation tends to zero: the first term has expectation bounded above by $o(1)$ and the second has limiting mean zero. Every vertex of $S'$ has positive limiting mass, so on each such vertex
$ frac(A_n(y)-1,delta_n) -> -C (sinh(t_k)+y_k cosh(t_k)). $
Both sides are affine in $y$, so this convergence holds throughout $S'$. On $K inter S'$ the left side is nonpositive. The limit vanishes at $x$ and has nonzero slope in coordinate $k$ alone. Thus $x_k$ is an extremum on $K inter S'=K inter F' inter \{A=B=1\}$. This is one of the forbidden extrema in the choice of $theta$, since the pair was recorded on $H$. The contradiction proves Theorem 4. #h(1fr) $square$

= Formal verification

*Partial.* In Lean, `facet_line_illumination` proves the $2^d$ bound of Theorem 1 for a compact full-dimensional intersection of half-spaces. Each normal is a scalar multiple of a member of a nonempty family of at most $d+2$ nonzero vectors. A single family indexed by $d$ bits gives a positive step into the actual interior at every point. The proof derives the two supporting levels on each line and full column rank. `tight_slab_illumination` selects a maximum-determinant basis, applies `max_det_exchange` to control the transformed coefficients and minors, and pulls the lights back through the affine map. `two_strip_illumination` constructs the common center and verifies signed sparsity. `sparse_box_illumination` proves the more general normalized Theorem 3, including simultaneous ties. The strict improvement, the matching formula, the nonpolyhedral argument and the covering equivalence are not formalized here.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[AHŽ\] D. Aiger, S. Har-Peled and G. Žužić. #link("https://arxiv.org/abs/2611.32334")[Hadwiger’s covering conjecture in three dimensions]. 2026.

\[B\] V. G. Boltyanski. A problem on the illumination of the boundary of a convex body. Izv. Mold. Fil. Akad. Nauk SSSR 10 (76) (1960), 77–84 (Russian).

\[BM\] V. Boltyanski and H. Martini. #link("https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.42/no.2/b42h2mar.pdf")[Covering belt bodies by smaller homothetical copies]. Beiträge Algebra Geom. 42 (2001), 313–324.

\[G\] Y. Gorodzha. #link("https://arxiv.org/abs/2609.23913")[Fractional illumination and the optimal exponential rate in Hadwiger’s covering conjecture]. 2026.

\[GM\] I. C. Gohberg and A. S. Markus. A certain problem about the covering of convex sets with homothetic ones. Izv. Mold. Fil. Akad. Nauk SSSR 10 (76) (1960), 87–90 (Russian).

\[H\] H. Hadwiger. Ungelöste Probleme, Nr. 20. Elemente der Mathematik 12 (1957), 121.

\[I\] I. Ivanov. #link("https://arxiv.org/abs/2607.08944")[Illuminating primitive polytopes]. 2026.

\[K\] S. Korsky. #link("https://hexagonmath.org/2612.07713v1")[Illuminating convex bodies with $O(d 2^d)$ directions]. 2026.

\[L\] F. W. Levi. Überdeckung eines Eibereiches durch Parallelverschiebung seines offenen Kerns. Arch. Math. 6 (1955), 369–370.

\[LT\] G. Livshyts and K. Tikhomirov. #link("https://arxiv.org/abs/1710.05070")[Cube is a strict local maximizer for the illumination number]. 2017.

\[P\] A. R. Pullagurla. #link("https://doi.org/10.5281/zenodo.24829822")[Notes on Hadwiger’s illumination problem], part C (line projections). Zenodo, 2026.

\[Pr\] A. Prymak. #link("https://hexagonmath.org/pdf/2612.00234v1")[Thirty-two illuminating directions for centrally symmetric convex bodies in $RR^4$]. 2026.

\[S\] A. Schejter. #link("https://hexagonmath.org/2612.01032v1")[Illumination of finite boundary sets and convex bodies with prescribed cube corners]. 2026.

\[W\] S. Wu. #link("https://arxiv.org/abs/2612.08811")[Five antipodal points and the illumination of a three-dimensional convex body]. 2026.
]
