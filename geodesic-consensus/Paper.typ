#set document(title: "Geodesic instability of binary consensus grows with the radius")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let Var = math.op("Var")
#set math.equation(supplement: none)
#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Geodesic instability of binary consensus grows with the radius]

23 December 2026]

*Abstract.* Colour a Boolean cube so that the balls of radius $T$ about its two constant words have opposite colours. From a uniform word, choose the order of the bit flips to maximize the number of colour changes, using each bit once. We prove a lower bound of order $T^(1/5)\/log^(2/5)(2T)$ on the expected maximum, independent of the dimension. The bound also holds on each sufficiently central weight layer. The proof controls the lower tail by projecting a family of starting words through a sequence of restrictions. A resampling argument keeps one colour present while the projections grow.

= The problem and the bounds

For $1<=T<N/2$ let $f:{0,1}^N -> {0,1}$ equal zero at weights at most $T$ and one at weights at least $N-T$. From $x$, flip all bits once each, in any order, ending at its complement. Write $W(x)$ for the maximum number of consecutive pairs of different colours on such a path. The order may depend on $x$. This is neither a random order nor a random walk.

In the terminology of #link("https://doi.org/10.1016/j.jcss.2015.03.002")[Fernandes and Stein], $max_x W(x)$ is the instability of a memoryless binary long-lived consensus rule. They state the Dolev–Rajsbaum minimization problem and conjecture minimum $2T+1$ (#link("https://arxiv.org/abs/1102.4100")[Problem 1.1 and Conjecture 1.2]). Their zig-zag argument gives $ceil((T-1)/(N-2T))+floor((T-1)/(N-2T))+3$ for the maximum. This can be considerably stronger near $N=2T+1$, but stays bounded when $N>=3T$. Here the bound grows even if $N$ is arbitrarily large compared with $T$.

Write $log=log_2$, $ell(t)=log(2t)$ for $t>=1$, and $Q(t)=t^(1/5)\/ell(t)^(2/5)$. Constants are absolute.

*Theorem 1.* For the uniform law on the whole cube, and separately for the uniform law on any layer of weight $w$ with $|N-2w|<=T/2$,
$ E W = Omega(Q(T)). $
More precisely, for integers $K>=0$ and $0<c<=1$ put $lambda=1+ln(1\/c)$ and $A=(K+1)lambda$. Then
$ (K+1) A^4 ell(A)^2 <= 2^(-142) T quad ==> quad P[W<=K]<c. $
In particular the maximum is $Omega(Q(T))$. There is no symmetry assumption on $f$. The conclusion need not hold at each start: majority on the first $2T+1$ bits changes once from the all-zero word. This rule respects the balls and has maximum $2T+1$, attained by alternating flips from a majority of one. We do not obtain the conjectured sharp lower bound.

#pagebreak()
= A statement about blocks

Group the physical bits into $B$ nonempty blocks. On each choose complementary strings called signs, and one prescribed string called the mark. The mark may be a sign. Other bits, if any, stay fixed. A sign word chooses one sign per block. From it we may flip all physical block bits once each in any order. Use $W$ for this maximum within the product. A _slice_ fixes some blocks to arbitrary physical strings. On the remaining $n$ blocks take independent fair signs. Choose one of the two colours as live and denote its indicator by $F$ and its current sign density by $p$. In dimension zero there is one signing.

*Theorem 2 (prescribing blocks).* Suppose $P[W<=K]>=c$ on the original sign cube. Put
$ q=1/(2^18 A), quad h=ceil(2^60 A^2 ell(A)), quad L=ceil((32(h+1))/q). $
If the original live density is at least $2^(-h)$, some live filling uses the marks except on at most
$ 2^140(K+1)A^4 ell(A)^2 $
blocks, where it uses signs. This counts the blocks not prescribed, even if one of their signs also equals the mark. The low starts and the live words need not intersect.

*Deduction of Theorem 1.* Suppose all fillings with at least $d$ marks and signs elsewhere are nonlive. At least $S=B-d+1$ exceptions are required. For the whole cube use a separate block for each bit and take a majority colour as live, breaking ties arbitrarily. Mark each bit with the opposite colour. Then $d=N-T$ works, so $S=T+1$. This direct singleton argument gives the strict fair-cube bound with no loss for atypical weights.

For a layer, put $s=|N-2w|$. Fix $s$ surplus bits to their surplus value and pair the remaining bits into $B=(N-s)/2$ blocks with signs $01,10$. Every signing lies in the layer. For each fixed placement choose a majority colour on these signings as live. Mark the pairs $00$ if one is live and $11$ otherwise. With $j$ marks the distance to the opposite constant word is at most $s+B-j$. Hence $d=B+s-T$ works, $1<=d<=B$, and $S=T-s+1>=T/2$. A path on the pairs extends to a full path by flipping the held bits last, so the maximum on the pairs is no larger than the original one at the same start.

In both applications $p>=1/2$ and the numerical hypothesis of Theorem 1 permits at most $T/4$ exceptions, a contradiction if the low probability is at least $c$. For the layer, randomly permute positions before drawing the signs. Each template word gives a uniform layer word since each image has $w!(N-w)!$ preimages. The strict bound survives this finite average even when the choice of live colour varies.

For the mean $G$ within either block product take $K=floor(2G)$, $c=1/2$ by Markov, including $G=0$ directly. The all-mark word is reachable from every live start, so $G>=1/2$. Theorem 2 gives $S=O((1+G)^5 log^2(2+G))$. If $G<=S$ use $1+G<=3G$ and $log(2+G)<=2ell(S)$; otherwise the bound is immediate. Thus $G=Omega(Q(T))$ since $T/2<=S<=2T$. Average over placements as before. $square$

*Proof strategy for Theorem 2.* Fix a family $cal(C)$ of original starts of mass at least $c$ with $W<=K$. Within every slice we will find large sets of coordinates on which the live colour tolerates arbitrary simultaneous changes. This allows us to prescribe marks. If the live density becomes small, a bounded number of sign choices restores it. Meanwhile we track how many changes a path from $cal(C)$ can already have made. A loss of live density can force this number up, but only after the corresponding family of reachable endpoints has grown sufficiently large. We prove the two estimates separately.

= How low starts constrain every slice

*Projection.* Fix $v$ original coordinates and a target signing there. Call a subset bad if no member of $cal(C)$ agrees there with the target. A uniform $s$-subset for $1<=s<=v/4$ is bad with probability at most $16lambda s\/v$.

Indeed take $l=floor(v/(4s))$ independent subsets, each including sites independently with probability $2s\/v$. Their union has independent inclusion probability at most $1/2$. At rate $1/2$ the mask is the agreement set of a fair original word with the target, so failure costs at most $1-c$. By monotonicity, if one of the $l$ draws is bad with probability $a$, then $1-(1-a)^l<=1-c$, giving $a<=ln(1\/c)\/l$. One draw has size of mean $2s$ and variance at most $2s$. The chance of size below $s$ is at most $2s\/(s+1)^2<=1/2$. Conditional on size the draw is uniform, and the bad probability increases with size by nesting. Thus the uniform $s$-set costs at most $2a$, proving the claim since $l>=v\/(8s)$. The empty mask always succeeds.

*Movement.* Work on any slice with $p>0$. For each $u$-set $R$ of remaining sites and each exterior signing, match disjoint pairs of live signings whose physical interval contains a nonlive point. An interval allows arbitrary values on the physical bits on which its endpoints differ, fixing all others. Choose a maximal matching once for each such fiber. Swap partners and leave unmatched words fixed. For a uniform live word and an independent uniform $u$-set, the probability of moving is at most $512 A u\/n$.

The case $u=0$ is immediate, as is $u>n\/(256lambda)$. Otherwise take $b=floor(n/(128lambda u))>=n\/(256lambda u)$ ordered disjoint uniform chunks of size $u$. Apply their swaps successively. Conditional on the entire list each swap preserves uniform live measure. Thus the expected number of moves is $b$ times the probability in question.

Now fix just the initial word $x$. Expose the chunks progressively, ending a segment on the first chunk that makes its accumulated union bad for $x$, including that chunk. At a new start the remaining list is uniform on at least $v=n-b u$ unused sites: the stopping rule has only seen the prefix. Failure somewhere in this segment is equivalent to failure on the entire remaining union, of size at most $b u<=v/4$. Its conditional probability is at most $16lambda b u\/v<=16\/127$. The expected number of segments is therefore at most two.

In each segment take one original low start agreeing on the union of the successful prefix. Those sites are still at $x$ at segment entry. First reach the actual entry values outside this union, flipping only necessary bits. Traverse each moving chunk of the prefix through its nonlive witness and on to the live partner. The chunks are fresh and disjoint, so there is no repeated flip. Finish by flipping all unused bits. Every move contributed at least two changes, hence there were at most $floor(K/2)$ successful-prefix moves. The last failing chunk contributes at most one more move. Different segments can use different origins; their paths are never concatenated. This proves the bound by dividing $2(floor(K/2)+1)$ by $b$.

*From matchings to boxes.* For a nonempty set $U$ of signings let $Q$ be its coordinate hull (fix only constant sites) and $I(U)$ the union of all pair intervals, including singletons. If $|I(U)|<4|U|/3$, then $U$ contains opposite corners of $Q$ and occupies more than three quarters of $Q$.

Delete constants and induct on dimension, the singleton case being immediate. Cut on a varying site. Each half is occupied and the larger side copies into the other half of $I(U)$ by pairing with a word there. Hence both sides contain more than $|U|/3$ words. If a side lacked a value of any other varying coordinate, switching just that coordinate by pairing with a word having the missing value would add more than $|U|/3$ distinct words outside $U$, impossible. Each side thus spans its half. At least one side satisfies the strict ratio since the two within-side interval unions are disjoint. By induction its intervals fill its half and its words occupy more than three quarters there. Copying those words across gives $|I(U)|>7|Q|/8$, whence $|U|>|Q|/2$. This ensures opposite corners, so $I(U)=Q$ and the stronger density follows.

For live $x$, let $D(x)$ consist of sites where changing just that site to some physical value can destroy liveness. In a fiber let $eta$ be the matched fraction of its live signings. When $eta<1/4$ the unmatched words $U$ have live physical pair intervals by maximality and satisfy the strict ratio above. Opposite corners therefore give a live box allowing *all physical fillings* of the variable sites, because opposite signs are complementary. Choose this box; for empty fibers or $eta>=1/4$ choose none.

Say $x$ aligns if it belongs to this box and the variable sites are exactly $R without D(x)$. A variable site is free. Corners with any extra free fixed site inject into live words outside the box: toggle one such sign, recovering the original by restoring all fixed sites. Outside words have fraction at most $eta$. Thus failure costs at most $2eta$ when a box exists and $4eta$ in general. Averaging the movement estimate gives
$ P["alignment fails"] <= 2048 A u\/n, quad "or" quad 2048 A t $
for a uniform $u$-set or independent site inclusion at rate $t$, respectively. An empty chunk aligns. Refreshing the variable signs fairly in the chosen box and staying put outside preserves uniform live measure for each chunk, by symmetry.

= Restoring a rare colour

*Noise estimate.* Under the fair sign law, let $Y$ resample each bit of $X$ independently at rate $t$, using a new fair bit. For any fixed event of mass $M$,
$ P[X,Y " both in the event"]<=M^(2/(2-t)). $
Here is the needed two-point hypercontractivity argument. For $1<s<=2$,
$ ((|a+b|^s+|a-b|^s)/2)^(2/s) >= a^2+(s-1)b^2. $
For $|a|>=|b|$ divide by $|a|^2$ unless both vanish. With $u=|b\/a|<1$ the even terms in the binomial average are nonnegative, so it is at least $1+s(s-1)u^2/2$. Apply the convex tangent inequality for power $2\/s$ and pass to $u=1$ by continuity. Interchanging $a,b$ in the other case strengthens the right side. Thus the one-bit operator $T_r$ retaining correlation $r=sqrt(s-1)$ maps $L^s$ into $L^2$ contractively. Tensorize: applying the induction hypothesis on the first group $x$ for fixed last bit $y$ leaves the mixed norm $norm(norm(T_y F)_(s,x))_(2,y)$. Minkowski with exponent $2\/s$ on $|T_y F|^s$ permits reversing the norms as an upper bound; then apply the one-bit inequality. Symmetry and composition of correlations give the estimate with $s=2-t$ by squaring the norm on an indicator.

*Reset lemma.* On any slice of live density $p>=2^(-4h)$ one can fix at most $L$ signs to leave density at least $2^(-h)$.

Take a uniform live word $X$, a Bernoulli-$q$ chunk $R$, and refresh in the chosen box to obtain $Y$. Take another independent rate-$q$ probe $P_0$. Alignment at $X$ on $R$ and at both endpoints on $R union P_0$ fails with probability at most $5 dot 2048 A q$: both marginals are uniform live conditional on the two masks. On union alignment the sets $D(X),D(Y)$ agree throughout the union. Given $R,X,Y$, the independent probe misses a difference of size greater than $j=ceil(8\/q)$ with probability at most $exp(-8)$. Thus entry alignment and drift at most $j$ hold except with probability at most $5 dot 2048 A q+exp(-8)$.

For each fixed chunk, a fiber of sign density $rho$ has its fair exterior weight multiplied by $rho\/p$ under live sampling. Hence $rho<p\/16$ costs at most $1\/16$. On alignment outside this exception the box occupies at least $3rho\/4$ of the whole fiber, so $|D(X) inter R|<=4h+5$. If $|D(X)|>L$, this count conditional on $X$ has mean $v>32(h+1)$ and variance at most $v$, giving probability at most $4\/v<1\/8$ of so small a count. Consequently
$ P[|D(X)|>L] <= (1\/16+2048 A q)/(7\/8)<1\/4. $

Couple the refresh to modified noise freezing all of $D(X)$ and resampling other sites at rate $q$ with the same bits and mask. The results coincide on entry alignment. Our successes have probability greater than half. Thus for some $0<=l<=L$, with probability at least $1\/(2(L+1))$ the input has degree $|D(X)|=l$, the modified output is live with degree at most $l+j$, and at least $l-j$ input nonfree sites are still nonfree with unchanged signs. We claim no stationarity for this modified rule.

Put $k=max(0,l-j)$. For every fixed $k$-set $S$ and signing $a$, restrict to $x_S=a$. On that subcube consider the event that $x$ is live, $S subset.eq D(x)$ and $|D(x)|<=l+j$, with $D$ computed before restriction. Let $M_(S,a)$ be its conditional mass and $b$ the largest conditional live density over these restrictions. Sum the two-endpoint probabilities for these fixed events under ordinary rate-$q$ noise on their complements, weighting each by $2^(-k)$. The noise estimate bounds a term before weighting by $M_(S,a) b^(q/2)$. A live start occurs at most $binom(l+j,k)$ times, so the sum is at most $p binom(l+j,k)b^(q/2)$.

For a lower bound return to the original fair input. At a live input of degree $l$, for each $k$-subset of $D(x)$ with its actual signs, require no resampling of the other $l-k$ nonfree sites. This has probability $(1-q)^(l-k)$; the remaining draw has exactly the modified law. Use the same modified draw to count successful subsets: on the preceding success at least one subset has both endpoints in its event. Thus the sum is at least $p(1-q)^(l-k)\/(2(L+1))$. The fixed-event estimate was never applied to a subset selected from its own random output.

Cancel $p$ and use $l-k<=j$, $l+j-k<=2j$. Then
$ log(1\/b) <= 2/q (log(2(L+1))+j log(1\/(1-q))+2j log(L+j+1)) <= h. $
Indeed $j<=2^22 A$, $h<=2^61 A^2 ell(A)$, $L<=2^25 A h$, and $L+j+1<=2^87 A^3 ell(A)$. The two size logarithms are bounded by $92ell(A)$ and $91ell(A)$, respectively, and $log(1\/(1-q))<=1$. The maximizing restriction proves the lemma.

= Projecting the starts

When we fix blocks, call them retired. On each slice let $rho(x)$ be the largest number of changes already attained on a prefix from some original member of $cal(C)$ to the current word, using only retired bits and each at most once. Unreachable words have rank $-infinity$. A witnessing prefix can finish to its own antipode, so $rho<=K$. Initially the rank-zero-or-higher family is $cal(C)$.

On retiring fresh sites to *any* prescription, write $(a,x)$ for an old word and $x$ for its remaining signs. Interpolate just those sites, with no flip needed on bits already correct. Thus
#math.equation(block: true, numbering: "(1)", $rho'(x)>=rho(a,x)+1_{F(a,x)!=F'(x)}.$) <rank>
Every rank threshold therefore contains the existential projection of the old family, a set of at least the old density. Different old witnesses need not share an origin; we only extend one prefix at a time.

A stage starts with $p>=2^(-h)$ and a rank family $H={x:rho(x)>=k}$ of sign density $a>=2^(-h-2)$. This holds for $k=0$ since $h>=log(1\/c)$. First bring $a$ to at least $1-2^(-h-4)$ while maintaining $p>=2^(-3h)$ between steps. Until this goal is reached put
$ b=min(a,1-a), quad u=log(1\/b), quad r=1/(100L). $
Then $1<=u<=h+4$, $r u<=1$ and some site remains.

*Survival.* For a rate-$r$ mask $R$ let $p_R$ denote density after prescribing the marks there. Among uniform live inputs, degree above $L$ costs at most $1\/4$ by the reset proof. At smaller degree, hitting a nonfree site costs at most $r L$. Outside these cases and alignment failure the whole chunk is variable, so simultaneous prescription is live. The mean conditional loss is at most $1\/4+r L+2048 A r<=0.27$. For each mask, $p_R$ is at least $p$ times the fraction of old live inputs surviving, by lifting the new label to the old cube. Markov gives $P_R[p_R<p\/2]<=0.54$.

*Projection gain.* Let $g=1_H$ and take a fair input on the whole slice. For fixed $R$ define
$ Z(R)=sum_(S: S inter R != emptyset) hat(g)(S)^2. $
Here the Walsh basis consists of products of independent signs; orthogonality and dimension give a basis. If $Y$ resamples the sites in $R$ of a fair $X$, only squared coefficients avoiding $R$ survive in $E g(X)g(Y)$. Since the total is $a$, we have $Z(R)=P[X in.not H,Y in H]$. This is at most the density gained by existential projection, whatever values are prescribed. Complementing $H$ leaves the nonconstant squares unchanged. Apply the noise estimate to the rarer side, now with random $R$:
$ mu=E Z >= b(1-b^(r/(2-r))) >= (ln 2) b r u\/4, $
using $1-exp(-x)>=x\/2$ for $0<=x=(ln 2)u r\/(2-r)<=1$.

*Simultaneous choice.* Let $M=max_i Z({i})$ and $Delta_i=Z(R)-Z(R without {i})$. Then $0<=Delta_i<=M$ and $sum_i Delta_i<=Z(R)$ since only sets hit exactly once contribute. We have
$ Var Z <= E sum_i Delta_i^2 <= M mu. $
Indeed expand in products of centered variance-one mask bits. Each nonconstant square occurs once in variance and once per member in the sum of one-site conditional variances. For site $i$ the latter contribution is $r(1-r)$ times the mean squared forced-in versus forced-out difference, at most $E Delta_i^2$.

If $M>=mu\/100$, fix a maximizing site to a sign with nondecreasing live density. Otherwise Chebyshev gives $P[Z<mu\/2]<=4M\/mu<0.04$, so there is a fixed mask with both $Z>=mu\/2$ and $p_R>=p\/2$; prescribe its marks. Either operation retires at least one site and
$ a' >= a + gamma r b u, quad gamma=(ln 2)\/400. $
If live density falls below $2^(-3h)$, it is still at least $2^(-3h-1)>=2^(-4h)$. Reset to $2^(-h)$; @rank preserves the rank density. All choices are made afresh on the new slice.

*Price.* Below half and before crossing, $a$ grows by a factor at least $1+gamma r u$, so $u$ falls by a factor at most $1-r\/800$ using $ln(1+t)>=t\/2$ on the unit interval. At or above half, before termination, $1-a$ decreases by a factor at most $1-gamma r u$, so $u$ increases by a factor at least $1+r\/400$. Before the last step $u<=h+4$. Including a crossing and a terminal overshoot, the step count satisfies
$ m <= (800\/r)(ln(h+2)+ln(h+4))+2 <= 2^18 L log(2h). $
Each step pays at most one sign and loses at most one bit of live density. From initial deficit at most $h$, exceeding $3h$ requires more than $2h$ steps. Thus there are at most $m\/(2h)$ intermediate resets. At the end restore $p>=2^(-h)$ once more if needed, preserving the near-full rank family.

= Finishing a stage

We need a stretch of retirements that uses only marks. First take an independent rate-$q$ chunk and a fair exterior. The mean fraction in its chosen box is at least $p(1-2048 A q)>=p\/2$. Two independent fair fillings with that exterior both land in the box with probability at least $p^2\/4$ by Jensen. Their difference mask $R$ has independent inclusion rate $q\/2$ and is independent of the first word before testing. On success all differences may simultaneously be set to their marks. Hence $E_R p_R>=p^2\/4$.

If $p>2^(-h-1)$ and $n>=256h\/q$, some such $R$ has $|R|>=q n\/4$ and $p_R>=2^(-4h)$. Indeed its size has mean $v=q n\/2>=128h$, and $E exp(-|R|)<=exp(-(1-exp(-1))v)$ by independence. The probability of size below $v\/2$ is at most $exp(-v\/8)<=exp(-16h)$. Without the joint choice we would have $E_R p_R<=exp(-16h)+2^(-4h)<2^(-2h-4)$, impossible.

Keep taking these steps until one condition fails. Dimension strictly decreases. If $n<256h\/q$, fix any remaining live signing and finish. Otherwise live density has fallen to at most $2^(-h-1)$. Lift the final label to the sign cube at the beginning of this stretch. The density drop forces disagreement on at least $2^(-h-1)$ of that cube. At most $2^(-h-4)$ were outside the starting rank family. Apply @rank once to the entire stretch: projection gives density at least $2^(-h-2)$ at rank $k+1$. Reset live density to $2^(-h)$ and start the next stage. The two populations still need not intersect.

No rank exceeds $K$, so there are at most $K+1$ stages. Including a separate reset after the stretch or a terminal allowance, each stage spends at most
$ m + (m\/(2h)+2)L + 256h\/q <= 2^20 L^2 log(2h)\/h <= 2^140 A^4 ell(A)^2 $
signs, using $32(h+1)\/q<=L<=2^25 A h$, $h<=2^61 A^2 ell(A)$ and $log(2h)<=65ell(A)$. All other retired sites were marked. This proves Theorem 2. $square$
