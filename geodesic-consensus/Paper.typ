#set document(title: "Geodesic instability of binary consensus grows with the radius", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let Var = math.op("Var")
#set math.equation(supplement: none)
#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Geodesic instability of binary consensus grows with the radius]

Daniel Berlin#footnote[The finite lower-bound certificate is formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/geodesic-consensus")[github.com/dberlin/random-agent-research/tree/main/geodesic-consensus].] \
23 December 2026]

*Abstract.* Colour a Boolean cube so that the balls of radius $T$ about its two constant words have opposite colours. From a uniform word, choose the order of the bit flips to maximize the number of colour changes, using each bit once. We prove a lower bound of order $T^(1/5)\/log^(2/5)(2T)$ on the expected maximum, independent of the dimension. The bound also holds on each sufficiently central weight layer. The proof controls the lower tail by projecting a family of starting words through a sequence of restrictions. A resampling argument keeps one colour present while the projections grow. For a band of $H-1$ free layers we also bound the cost of flips that do not change the colour. The conjectured worst-case value is correct to leading order when $H=o(T^(1/5))$. On one or two free layers the worst deficit in mean over uniform starts has square-root order. For one free layer in dimensions 12, 14 and 16 we obtain the exact minimum of the best-start maximum.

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

*Projection.* Fix any subset of original coordinates and any target signing. A mask is good if some member of $cal(C)$ agrees with the target on it. Include each of the chosen coordinates independently at rate $t<=1\/(10lambda)$. Then the mask is good with probability at least half.

Indeed take $m=ceil(4lambda)<=5lambda$ independent copies. Their union has independent inclusion rate at most $m t<=1/2$. At rate $1/2$ on the full product the mask is the agreement set of a fair original word with the target, hence good with probability at least $c$. Deleting coordinates preserves goodness. If a single copy succeeds with probability $a$, success of the union requires all copies to succeed, so $c<=a^m$. But $2^(-m)<=exp(-m/2)<c$.

*Movement.* Work on any slice with $p>0$. For each chunk $R$ of remaining sites and each exterior signing, match disjoint pairs of live signings whose physical interval contains a nonlive point. An interval allows arbitrary values on the physical bits on which its endpoints differ, fixing all others. Choose a maximal matching once for each such fiber. Swap partners and leave unmatched words fixed. For a uniform live word and an independent rate-$t$ chunk, the probability of moving is at most $64 A t$.

The cases $t=0$ and $32lambda t>=1$ are immediate. Otherwise set $b=ceil(1\/(32lambda t))$. Assign each site independently to one of $b$ labelled chunks with probability $t$ each, leaving it unused with probability $1-b t$. Apply the swaps in label order. Conditional on the entire list, each swap preserves uniform live measure. As each chunk has the same marginal, the expected move count is $b$ times the probability in question.

Now fix just the initial word $x$. Expose the chunks progressively, ending a segment on the first chunk that makes its accumulated union fail projection against $x$, including that chunk. At a new start after $i$ chunks, the remaining union includes each unused site independently at rate $(b-i)t\/(1-i t)<=b t\/(1-b t)<=1\/(15lambda)$: the stopping rule has seen only the prefix. Failure somewhere in the segment is equivalent to failure on this entire remaining union, so its conditional probability is at most half. The expected number of segments is at most two.

In each segment take one original low start agreeing on the union of the successful prefix. Those sites are still at $x$ at segment entry. First reach the actual entry values outside this union, flipping only necessary bits. Traverse each moving chunk of the prefix through its nonlive witness and on to the live partner. The chunks are fresh and disjoint, so there is no repeated flip. Finish by flipping all unused bits. Every move contributed at least two changes, hence there were at most $floor(K/2)$ successful-prefix moves. The last failing chunk contributes at most one more move. Different segments can use different origins; their paths are never concatenated. This proves the bound by dividing $2(floor(K/2)+1)$ by $b$.

*From matchings to boxes.* For a nonempty set $U$ of signings let $Q$ be its coordinate hull (fix only constant sites) and $I(U)$ the union of all pair intervals, including singletons. If $|I(U)|<4|U|/3$, then $U$ contains opposite corners of $Q$ and occupies more than three quarters of $Q$.

Delete constants and induct on dimension, the singleton case being immediate. Cut on a varying site. Each half is occupied and the larger side copies into the other half of $I(U)$ by pairing with a word there. Hence both sides contain more than $|U|/3$ words. If a side lacked a value of any other varying coordinate, switching just that coordinate by pairing with a word having the missing value would add more than $|U|/3$ distinct words outside $U$, impossible. Each side thus spans its half. At least one side satisfies the strict ratio since the two within-side interval unions are disjoint. By induction its intervals fill its half and its words occupy more than three quarters there. Copying those words across gives $|I(U)|>7|Q|/8$, whence $|U|>|Q|/2$. This ensures opposite corners, so $I(U)=Q$ and the stronger density follows.

For live $x$, let $D(x)$ consist of sites where changing just that site to some physical value can destroy liveness. In a fiber let $eta$ be the matched fraction of its live signings. When $eta<1/4$ the unmatched words $U$ have live physical pair intervals by maximality and satisfy the strict ratio above. Opposite corners therefore give a live box allowing *all physical fillings* of the variable sites, because opposite signs are complementary. Choose this box; for empty fibers or $eta>=1/4$ choose none.

Say $x$ aligns if it belongs to this box and the variable sites are exactly $R without D(x)$. A variable site is free. Corners with any extra free fixed site inject into live words outside the box: toggle one such sign, recovering the original by restoring all fixed sites. Outside words have fraction at most $eta$. Thus failure costs at most $2eta$ when a box exists and $4eta$ in general. Averaging for a rate-$t$ chunk gives
$ P["alignment fails"] <= 256 A t <= 2048 A t. $
We use the looser constant below. An empty chunk aligns. Refreshing the variable signs fairly in the chosen box and staying put outside preserves uniform live measure for each chunk, by symmetry.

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

#pagebreak()
= Starts near the middle in a narrow band

Here the objective is to make almost *every* flip count. Identify words with their sets of ones and put $D(S)=N-W(S)$. Reversing the order from the complementary start preserves the optimum. Write $H=N-2T$ for the distance between the forced layers. All asymptotic estimates below are uniform in the table. We use $norm(X)_p=(E |X|^p)^(1/p)$ for real $p>=1$.

*Theorem 3 (one and two free layers).* Let $r=T+1>=2$ and take the start uniformly on any one free layer.

- For $N=2r$, $E D <= (sqrt(pi/2)+o(1))sqrt(r)$ and $E exp(D^2/(32(r+1)))<=2$.
- For $N=2r+1$, $E D <= (sqrt(pi)+o(1))sqrt(r)$ and $E exp((D-2)_+^2/(128(r+1)))<=2$.

In both cases $max_f norm(D)_p$ is of order $min(r,sqrt(p r))$ for large $r$, uniformly in $p$. The order is sharp, not necessarily the displayed mean coefficients. A table with a large deficit at typical starts may still have an optimal start with no silent flips.

*Theorem 4 (growing bands).* For a uniform start of any weight $w$, put $u=min(w,N-w)$. Then
$ norm((2u+1-W)_+)_p <= C (u+1)^(5/6) H^(2/3) (H+p)^(1/6). $
In particular if $H=o(T^(1/5))$, the minimum over tables of the maximum over starts is $2T+o(T)$. This is a leading-term result, not exact equality. Moreover, when $N>=2r$, $0<epsilon<=1$ and $H<=c_1 epsilon^(6/5) r^(1/5)$, the fraction of all $r$-sets with $W<=(2-epsilon)r$ is at most $exp(-c_2 epsilon^6 r/H^4)$ for absolute positive $c_1,c_2$.

== Coupling consecutive choices

The reference experiment independently permutes the original zeros and the original ones. A prescribed legal pattern of insertions and deletions reads from the corresponding lists. At a vertex $Y$ immediately after insertion and before deletion, the possible incoming and outgoing sites are $Y without S$ and $Y inter S$. After deletion and before insertion they are $S without Y$ and the complement of $S union Y$. Given $S,Y$, the two relevant sites have uniform marginals on their classes, by counting the orders within each used and unused portion. Given $Y$ alone when $S$ is uniform on its layer, the split of the candidates is uniform of the prescribed sizes. These statements also apply to a set of active sites with a fixed exterior.

Give each candidate site $z$ a probability law $mu_z$ of a tag. Average separately over incoming and outgoing sites to get laws $P,Q$. Match the tags with mass $min(P(t),Q(t))$ at $t$ and couple the remaining disjoint masses independently after normalization. Given the actual incoming tag, sample its partner conditionally. Given outgoing tag $t$, choose site $z$ in the outgoing class of size $d$ with probability $mu_z(t)/(d Q(t))$. Only positive denominators are used. The outgoing joint probability of $z,t$ is exactly $mu_z(t)/d$. The probability of unequal tags is the total variation distance $V$ of $P,Q$.

Start uniformly with the prescribed first tag. Flipping the outgoing site determines the next vertex and incoming site. Thus the joint marginal of vertex, site and carried edge tag is preserved by induction at fixed start. For tags computed afresh at the next vertex only the site marginal is needed. One may also restart with a fresh uniform site at a prescribed boundary. We never condition this argument on the preceding matches having succeeded.

== The price of a uniform split

Split $q>=2$ candidates uniformly into $I,I^c$ of sizes $i,q-i$ with both nonempty. Put $h_i=min(i,q-i)$ and $c_i=q/sqrt((q-1)i(q-i))$. For vectors $v_z$ in a Euclidean space with average $overline(v)$,
$ E norm(overline(v)_I-overline(v)_(I^c))^2 = c_i^2/q sum_z norm(v_z-overline(v))^2. $
Indeed the difference is $q/(i(q-i))$ times the centred sum on $I$. Expand the square with inclusion probabilities $i/q$ and $i(i-1)/(q(q-1))$; the off-diagonal inner products sum to minus the diagonal sum. We have $c_i<=2/sqrt(h_i)$ and $sum_i 1/sqrt(h_i)<=2sqrt(2q)$ by integration.

Suppose that exchanging one member of the smaller class changes a statistic $F$ by at most $d$. Expose that class in uniform order. Two next choices have completions paired by transposing them, so each conditional mean increment has range of length at most $d$. A centred variable on such an interval has log moment generating function at most $t^2 d^2/8$: its second derivative is a tilted variance, at most $d^2/4$ by comparison with the midpoint. Iteration and exponential Markov give $P(F-E F>x)<=exp(-2x^2/(h_i d^2))$ for $x>0$ (constant statistics are immediate). For $d=2/h_i$ integration gives $E exp(h_i(F-E F)_+^2/4)<=2$, hence $norm((F-E F)_+)_p<=4sqrt(p/h_i)$ by maximizing $x^p exp(-h_i x^2/4)$.

For binary tags let $K$ of the $q$ sites be red, $u=K/q$, and $X$ the red count in $I$. Put $B=i(q-i)$ and $Z=q X-i K$. The variation distance is $delta=abs(Z)/B$. The split identity gives $E delta^2=c_i^2 u(1-u)$.

There are $U=(K-X)(i-X)$ exchanges increasing $X$ and $U+Z=X(q-K-i+X)$ decreasing it. Reversing an exchange gives $E[U g(X+1)]=E[(U+Z)g(X)]$. Subtract $E[U g(X)]$ and take $g(X)=Z^(2n+1)$. The derivative of $z^(2n+1)$ is convex, so its integral from $Z$ to $Z+q$ is bounded by the trapezoid. Reversing again at the shifted endpoint gives
$ 2 E Z^(2n+2) <= (2n+1) q E[(2U+Z)Z^(2n)] <= (2n+1) q B E Z^(2n), $
since the two kinds of exchanges are disjoint. Hence $E Z^(2n)<=n! (q B)^n$. As $h_i q<=2B$, the exponential series gives $E exp(h_i delta^2/4)<=sum_(n>=0) 2^(-n)=2$.

For any $0<=R(S)<=sum_j E[delta_j | S]$, with these bounds after averaging the starts, put $L=sum_j h_j^(-1/2)$. Jensen's inequality conditional on $S$ and with weights $h_j^(-1/2)\/L$ gives
$ E exp(R^2/(4L^2))<=2. $
Here $j$ indexes the splits with multiplicity; no independence is needed. Empty sums give $R=0$.

For the leading constant, write $p_x=binom(K,x)binom(q-K,i-x)/binom(q,i)$ and $l=floor(i K/q)$. With $a_x=(K-x)(i-x)p_x$, consecutive ratios give $(q x-i K)p_x=a_(x-1)-a_x$. Summing above $l$ and doubling yields $E|q X-i K|=2(K-l)(i-l)p_l$. We use a uniform finite bound, including monochromatic populations:
$ E delta <= sqrt(2/pi) sqrt(q/(i(q-i))) sqrt(u(1-u)) + 2(1/i+1/(q-i)). $

Indeed put $a=l$, $b=i-l$, $c=K-l$, $d=q-K-i+l$. Then $0<=b c-a d=i K-q l<q$. For positive cells,
$ p_l^2 dot 2 pi q a b c d <= K(q-K)i(q-i). $
To see this, expand the factorials in $p_l$ by Stirling's formula. The correction $n!/(sqrt(2 pi n)(n/e)^n)$ decreases to one. Pair the four margins $K,q-K,i,q-i$ with $a,d,b,c$ respectively; all correction ratios are at most one, as is the reciprocal correction at $q$. The remaining exponential is at most one: its log before squaring is $sum_x x log(m_x/x)$ over the four cells, where $m_x$ is the product of the corresponding margins divided by $q$. Use $log t<=t-1$ and $sum_x m_x=q$.

Since $(a d)^2<=a b c d$, we get $a d p_l<=sqrt(K(q-K)i(q-i)/(2 pi q))$. This last bound holds also for a zero cell, since then $a d=0$. Now $b c p_l<=a d p_l+q$, proving the estimate. The additive terms sum to $O(log q)$. The leading weights sum to at most $pi sqrt(q)$: the convex function $1/sqrt(x(1-x))$ at each $i/q$ is bounded by its average on the centred interval of length $1/q$, and its integral over the unit interval is $pi$.

== One free layer

For $N=2r$ the optimum deficit is exactly the minimum number of unequal labels along $r$ disjoint swaps from $S$ to its complement. Equal labels allow the two flips through the oppositely coloured forced layer, and unequal labels give one change. Conversely between successive middle visits a path uses $k$ insertions and $k$ deletions. For $k>=2$ all intermediate labels agree, so at least $2k-2>=k$ flips are silent, enough to pay for any rematching into swaps. The case $k=1$ is immediate.

Bookkeep each swap as deletion then insertion. At the $i$th intermediate $(r-1)$-set $Y$ tag a missing site $z$ by $f(Y union {z})$. Delete uniformly and use the coupling for the insertion. The classes have sizes $i,q-i$ for $q=r+1$. Thus $D(S)<=sum_i E[delta_i | S]$. After averaging starts, the split at fixed $Y$ is uniform. The preceding estimates with $sqrt(u(1-u))<=1/2$ give the first mean coefficient $pi sqrt(2/pi)/2$ and $L<=2sqrt(2q)$ gives the exponential bound. The swaps may now be performed in their best physical orders. Some middle start has deficit at most the mean; reversing if necessary gives a path starting at colour one or ending at colour zero.

== Two free layers

For $N=2r+1$ begin at a lower $r$-set. Bookkeep insertion then deletion $r$ times with one last insertion, writing the vertices $A_0,B_1,A_1,...,B_r,A_r,B_(r+1)$. Tag each candidate by the colour of the neighbour obtained by flipping it. Recompute the tags locally. Both interior types at index $i$ have classes $i,q-i$ with $q=r+1$. Couple at each, starting with a uniform insertion.

Assign each silent one-one edge to its upper endpoint and each silent zero-zero edge to its lower endpoint. When an interior vertex receives both edges, reverse these two flips. At an upper one the replacement visits weight $r-1$ between ones, and at a lower zero it visits weight $r+2$ between zeros. Both edges now change. These intervals share no edges and touching intervals retain their shared endpoint. A single assignment occurs at an eligible centre precisely for unequal neighbour colours. The two endpoints cost at most two. Thus
$ D(S)<=2+sum_(i=1)^r E[bold(1)_(f(B_i)=1) delta_i^B + bold(1)_(f(A_i)=0) delta_i^A | S]. $

At a centre $Y$ write $b=1$ on the upper layer and $b=0$ on the lower. Let $s$ be the fraction of its $q$ neighbours on the other layer with colour $b$. The split estimate uses
$ bold(1)_(f(Y)=b) sqrt(2s(1-s)) <= (bold(1)_(f(Y)=b)+s)/2. $
Indeed $8s(1-s)<=(1+s)^2$ by $(1-3s)^2>=0$. Each reference centre is uniform on its layer. Its uniform neighbour is uniform on the opposite layer since all degrees are $q$. Thus the two right sides sum to one in expectation: on each layer the probabilities of colours zero and one add to one. Summing the leading weights and the two rounding errors gives
$ E D <= 2 + sqrt(pi q) + 8(1+ln r). $
Dropping the indicators gives $L<=4sqrt(2q)$ for $(D-2)_+$. Reversal handles the upper start.

== Why the square-root scale is necessary

Either exponential bound gives $norm(D)_p=O(sqrt(p r))$ by maximizing a power times a Gaussian, and $D<=N$. On the lower free layer use the parity of intersection with a fixed $r$-set $J$ and label every higher layer one. Between successive visits to weight $r$, an excursion of two flips changing the count in $J$ costs a silence by parity; a longer excursion of $2k$ flips costs at least $2k-2>=k$, covering the count change. In odd dimension the final $2k+1$ flips after the last visit cost at least $2k$ against a count change at most $k+1$. Thus $D(S)>=abs(2abs(S inter J)-r)-1$ in either dimension.

In odd dimension discard one fixed site outside $J$, replacing it if present by a uniformly chosen missing site among the other $2r$. The resulting $r$-set is uniform there by symmetry. In even dimension use $S$ itself. Its intersection count $X$ has mass $binom(r,j)^2/binom(2r,r)$ at $j$, and $Z=|2X-r|<=D+3$. For $0<=t<=r$,
$ P(Z>=t)>=c exp(-C t^2/r). $
For $t>=r/4$ use the atom at $r$, of mass at least $4^(-r)$. Otherwise sum from $(r+t)/2$ to $(r+t)/2+sqrt(r)/8$. For $r>=256$ there are at least $sqrt(r)/16$ integers in this interval, all in $[r/4,3r/4]$. Stirling and Taylor expansion of binary entropy at $1/2$ bound each mass below by $c r^(-1/2)exp(-C(j-r/2)^2/r)$. Smaller $r$ use the endpoint atom with reduced $c$. Taking $t=min(r,sqrt(p r))$ gives $norm(Z)_p>=c' t$, and the subtraction of three is absorbed uniformly for large $r$. This proves Theorem 3. $square$

= Transport through a growing band

We prove Theorem 4 by carrying a *distribution* of possible settings for a buffer of bits. A common setting along a short stretch will make every flip in that stretch count. The number of possible settings is exponential, but only a second moment of their densities enters the estimate.

*Finite estimate.* Let $r>=1,s>=0$ be integers, $N=2r+s$ and $H=s+2$. The rule is zero below $r$ and one above $r+s$. Take a uniform start of weight $r+j$ for any $0<=j<=s$. For integers $a>=2H,b>=1$, choose any integer $P>=ceil(r/b)$ with $a P<r$. Then for real $p>=1$,
#math.equation(block: true, numbering: "(1)", $norm(D)_p <= s+2a P+128r H^2/(a+1)+16b sqrt(2(N+1))(sqrt(H)+sqrt(p)).$) <packets>

== Two bounds for settings

First consider a uniform split as in the proof of Theorem 3. Suppose the candidate tag laws have densities $g_z$ relative to a common probability law $nu$ with $integral g_z^2 dif nu<=L$. Apply the vector split identity in $L^2(nu)$. The average squared centred norm is at most $L$, so Cauchy's inequality gives $E V<=sqrt(L/h_i)$ for the variation distance between the average laws. A single exchange changes it by at most $1/i+1/(q-i)<=2/h_i$. Hence
$ norm(V)_p <= (sqrt(L)+2sqrt(p))/sqrt(h_i). $

Indeed put $A=(sqrt(L)+2sqrt(p))/sqrt(h_i)$ and $t=p/A$. The exchange argument above gives $ln E exp(t(V-E V))<=2t^2/h_i$, even using the weaker bound $t^2 d^2/2$ per exposure. Since $2t/h_i<=A-E V$, the inequality $V^p<=A^p exp(t(V-A))$ gives $E V^p<=A^p$ directly.

Next fix $2a+1$ sites with $r+j-a$ ones in the exterior. For a distinguished site $z$ take $l$ uniformly from $a-j-1,...,a+s-j$, then a uniform $l$-set on the other $2a$ sites. Let $p_z$ be the chance that adding $z$ changes the label. The levels are legal since $a>=2H$, and the extreme weights before the first and after the last addition are $r-1,r+s+1$.

For a nonempty group $M$ of $m$ sites, average over $z$ uniform in $M$. At fixed $l$ the probabilities of the lower set $X$ and upper set $Y$ are respectively
$ abs(M without X)/(m binom(2a,l)), quad abs(M inter Y)/(m binom(2a,l)). $
Relative to the uniform levels these densities are the displayed counts divided by their means. The means are $m(2a+1-l)/(2a+1)$ and $m(l+1)/(2a+1)$, both at least $m/4$. Each variance is at most $m$ by nonpositive covariances between distinct sampling indicators. Thus each law differs from uniform by variation at most $2/sqrt(m)$. Change probability dominates signed expected increment, and the uniform increments telescope from zero to one over the $H$ levels. Consequently
$ 1/m sum_(z in M) p_z >= 1/H-4/sqrt(m). $
Taking the group with $p_z<1/(2H)$ shows that fewer than $64 H^2$ sites are bad.

For fixed buffer sites the unconditioned setting law $pi$ is common to all tests. On a good edge use it conditioned on change; on a bad edge use a separate null tag. Relative to $nu=(pi+delta_("null"))/2$ the squared density integral on a good edge is $2/p_z<=4H$, and at null it is two. The law is unchanged by reversing the edge.

== From tags to physical paths

At fixed start choose uniformly $P$ disjoint ordered buffers of $2a$ sites, each with $a$ original ones and $a$ original zeros. Equivalently first choose the partition uniformly, fill the buffers independently and uniformly with balanced words, and choose a uniform $(k+j)$-set on the remaining $2k+s$ active sites, where $k=r-a P>=1$. Indeed permutation symmetry gives a uniform start and each compatible partition has the same probability.

Bookkeep $k$ insertion-deletion pairs on active sites in successive packets of at most $b$ pairs, each with a fresh buffer. There are at most $P$ packets. Earlier buffers are complemented and later ones unchanged. At each lower active vertex the number of exterior ones off the current buffer and edge site is $k+j+a(P-1)=r+j-a$. Thus the test law is determined by the edge and oriented buffers, without knowing which active bits were originally ones.

Launch each packet with a uniform unused original zero and its tag. At the upper vertex of pair $i$ the present sites split into $i$ additions and $k+j+1-i$ surviving original ones. After deletion, if there is another insertion in the packet, absent sites split into $i$ deletions and $k+s-j-i$ unused original zeros. Both required parts are nonempty. Couple tags at every interior transition, keeping the traversed edge's tag at the next vertex. At each packet boundary retain just the active state. The reference marginals proved above apply even though successes may be dependent.

Two distinct averages matter here.

- For a launch, keep the start fixed and average over compatible partitions. In the reference marginal condition on the union of the launch site and its buffer and on the exterior word, *not* on the partition inside that union. Permutations of the $a+1$ original zeros in it preserve these data and the reference experiment, and act transitively on possible launch sites. All use the same restricted table. Thus null probability is at most $64H^2/(a+1)$. This is symmetry of the sampling, not of the rule.
- For an interior transition, instead fix oriented buffers and the current active vertex, averaging over starts. The candidate laws are fixed and the split is uniform. Apply the variation estimate with $L=4H$. For upper vertices $q=k+j+1$, for lower ones $q=k+s-j$. Each list uses each index $1<=i<q$ at most once and costs at most $2sqrt(2(N+1))$ in the sum of $h_i^(-1/2)$. A list with $q=1$ has no transitions.

When tags agree throughout a packet and are nonnull, flip exactly the buffer sites differing from the common setting, execute the packet, then flip the remaining buffer sites. Otherwise execute the packet with unchanged buffer and then complement it. Either way the exterior for later packets is identical. Complement unused buffers and flip the $s$ remaining active sites. Every physical site is used exactly once.

Charge $s+2a P$ for all flips outside the pairs. For null launches pay twice the actual packet lengths in pairs, totalling $2k$ before the probability factor. From a nonnull launch, failure costs at most $2b$ per mismatch. Bound the optimum at each start by the conditional mean charge. Conditional Jensen followed by the triangle inequality in $L^p$ gives
$ norm(D)_p <= s+2a P+2k (64H^2)/(a+1)+8b sqrt(2(N+1))(2sqrt(H)+2sqrt(p)), $
which implies the finite estimate (@packets). No physical setting is ever assigned to the null symbol.

== Choice of scales and arbitrary layers

For $s<=r$ put $rho=(H^4(p+H)/r)^(1/6)$. If $rho>=1/8$, use $D<=3r<=24r rho$. Otherwise take $a=ceil(H^2/rho)$ and $b=ceil(H^2/rho^2)$. Then $a>=2H$, $b<=2H^2/rho^2<=r$ and $a P<=2a r/b<=4r rho<r$. We have $s<=H<=r rho$, $r H^2/(a+1)<=r rho$ and
$ b sqrt(N+1)(sqrt(H)+sqrt(p))<=20H^2 sqrt(r(p+H))/rho^2=20r rho. $
Thus the deficit norm is $O(r^(5/6) H^(2/3)(H+p)^(1/6))$.

For odd $N=2n+1$ and $w<=n$, reserve $2(n-w)$ uniformly chosen original zeros, flipping half before and half after the inner path. Given the reserved sites, the remaining start is uniform at weight $w$ by counting. During the inner path the exterior is balanced and the inner tolerance is $T'=T-(n-w)$. The width $H$ is unchanged. If $H=1$, alternating insertions and deletions in the forced inner majority gives all $2w+1$ changes. Otherwise if $T'>=0$ and $s=H-2<=r'=T'+1$, apply the preceding estimate at $r'$ to the inner table. The start is on a free layer and $r'<=w+1$. If either condition fails, $H$ is at least a constant times $w+1$ and the trivial bound $2w+1$ suffices. In all cases the outer flips can only add changes.

For even $N$ append an ignored bit. The same tolerance is respected, with width $H+1<=2H$. For $w<=N/2$ condition on the ignored bit starting zero, of probability at least one half. The projected start is uniform and deleting that flip preserves all changes; conditioning costs at most $2^(1/p)$ in norm. Complementary starts cover the other layers.

At $w=T,p=1$ some start therefore gives at least $2T+1-O(((T+1)H)^(5/6))$ changes. Majority on $2T+1$ sites gives the matching leading upper bound. For the final assertion take $w=r$ and $p=c_2 epsilon^6 r/H^4$. The hypothesis gives $p>=1$ if $c_1^5<=c_2$. The norm divided by $epsilon r$ is at most $C'(c_1^(5/6)+c_2^(1/6))$. Choose $c_2=(2e C')^(-6)$ and $c_1=c_2^(1/5)$. Markov's inequality gives the stated $exp(-p)$ bound. $square$

#pagebreak()
= Exact values from a common start

*Theorem 5.* For $(N,T)=(12,5),(14,6),(16,7)$ the minimum of $max_x W(x)$ is respectively $11,13,15$. In the first two cases the minimum is unchanged if one requires a _well-ending_ order: the start has weight $N/2$ and either the start is coloured one or the end is coloured zero.

Put $N=2r$. Identify the free layer with the $r$-subsets of the sites. A swap removes one site and inserts another. Throughout this section the supports of successive swaps are pairwise disjoint. We count _starts_, not paths: the same start may have many witnesses. This distinction lets two shorter paths meet at a single prescribed table entry.

== Eighteen starts on seven sites

*Lemma.* In every binary colouring of the triples on seven sites at least 18 of the 35 triples start three monochromatic swaps. The same holds for four-sets. Both bounds are sharp.

A sequence of three unit swaps between disjoint triples necessarily uses six different sites. Call a pair of disjoint triples blocked if they have the same colour but no such monochromatic sequence joins them.

*No blocked pair.* Every unsuccessful triple has all its disjoint neighbours in the other colour. Two failures of the same colour must intersect. Two of opposite colours meet in at most one site: otherwise the complement of their union contains a triple required to have both colours. Adjoin an eighth site to every red failure and replace each blue failure by its complement within the seven sites. The resulting distinct four-sets intersect pairwise in at least two sites.

Here is an elementary bound of 17 for this last family. Fix a member $A$ if the family is nonempty. Other members exchange one or two sites of $A$ with sites outside it. Put the single exchanges on a $4 times 4$ board of departures and arrivals. A double exchange $(R,S)$ forbids all four singles in the square $(A without R) times (A^c without S)$. Two double exchanges satisfy
$ abs(R inter R')+abs(S inter S')>=2. $
Group the six choices on each side into three complementary pairs. Each of the resulting nine blocks contains at most two exchanges: opposite corners are incompatible. If two share $R$ they use complementary arrival pairs, so both other blocks in that column are empty. If they share $S$ the analogous row is empty elsewhere. Each empty block receives at most one charge in each direction. Thus there are at least as many empty blocks as blocks holding two exchanges, and at most nine double exchanges.

Their forbidden squares cover at least as many cells as there are double exchanges. Indeed, with covered row lengths $a>=b>=c>=d$ the number of distinct squares in the union is at most
$ binom(b,2)+2 binom(c,2)+3 binom(d,2), $
by choosing a row pair and then two common columns. For total area at most eight this is at most six, for area at most five it is at most one, and below four it is zero (substitute $0<=d<=c<=b<=a<=4$). For area at least nine use the block bound. Hence the number of single and double exchanges together is at most 16. Including $A$ gives at most 17 failures.

*Blocked pair.* This case uses a finite check. Call the two poles red. Of the twenty triples on their six sites, the other eighteen are the nine single exchanges from each pole towards the other. Enumerate their binary labels, discarding a pattern whenever a red neighbour of one pole is one swap from a red neighbour of the other. This leaves 1,650 patterns, covered by 58 representatives under permutations within each pole and interchange of the poles. The fifteen labels through the seventh site remain free.

The following recipe reproduces the lower-bound check. For each representative make a bit vector per triple indexed by all $2^15$ assignments of the free labels. For each start, order its three departures and choose three ordered arrivals from the four other sites. Intersect the four visited red vectors, do the same for blue, and take the union of both answers over the $6 dot 24$ orders. Add the 35 resulting indicators separately at each assignment. Every sum is at least 18. The Lean certificate checks coverage under the 72 site permutations and needs only 1,625 witness paths in total across the representatives. It checks each path, counts each start at most once and proves the bound for every assignment; it need not trust the search that selected the paths.

For equality colour by parity of intersection with three marked sites. Every monochromatic swap stays within one class of sites. Thus a successful triple with $j$ marked sites needs $2j<=3$ and $2(3-j)<=4$. Exactly the $3 binom(4,2)=18$ triples with $j=1$ work, by matching within classes. Complementation gives the four-set version. $square$

== The seventy starts on eight sites

On the four-sets of eight sites let $M$ count starts of three monochromatic swaps, and $G$ starts of four swaps with at most one colour change. Fix one site present and apply the lemma to the remaining triples. Fix it absent and use the four-set version. The two start families are disjoint. A fourth swap is always available, so
$ G>=M>=36, quad M+G>=72. $
These bounds are attained together. For parity on four marked sites the marked count goes from $j$ to $4-j$ in four swaps. Each unit of movement costs a colour change, so $abs(2j-4)<=1$ is necessary. All $binom(4,2)^2=36$ balanced starts admit a monochromatic matching. Consequently on every product of two such layers at least $2 dot 70 dot 36-70^2=140$ cells start three monochromatic swaps in both directions, by counting the two sets of marks on the same table.

== Joining the arms and counting physical flips

On five sites at least six of the ten pairs start two monochromatic swaps. One small enumeration suffices: for each of the $2^10$ edge colourings of the complete graph, mark both ends of every monochromatic three-edge path on four distinct vertices, where the ends mean the first and last edges. These are exactly the desired pairs. The numbers of colourings with six through ten marked pairs are respectively $50,280,150,260,284$.

On twelve sites split the coordinates into five and seven, using pairs and four-sets respectively. On the resulting $10 times 35$ table at least $35 dot 6+10 dot 18-350=40$ cells start both arms. On fourteen sites use triples and four-sets on two seven-site blocks, giving at least $2 dot 35 dot 18-35^2=35$ common starts. Reverse the first arm and follow the second. The two blocks are disjoint, so this gives $r-1$ monochromatic swaps. On sixteen sites do the fourteen-site construction with one additional present site and one absent site held fixed. Append a swap of this pair. Now there are seven swaps, with at most one switch.

A monochromatic swap earns two physical changes: pass through the neighbouring forced layer of the opposite colour. An unequal swap earns one. If all $r-1$ swaps are monochromatic, append the remaining swap to reach the complement. At least $2r-1$ changes result. Reversing if necessary makes the order well-ending. If there is one switch, orient the history from one to zero. Remove the untouched present site from the starting set and begin one layer lower. Insert that site, execute the history, then insert the untouched absent site into the upper ball. All sites are used once, and the score is $1+2(r-1)-1+1=2r-1$. This second construction need not be well-ending. Majority on $2r-1$ sites ignores one flip, so no order can score more than $2r-1$ for that rule. This proves Theorem 5. $square$

== Avoiding deleted vertices

*Corollary.* Delete at most five, two or ten middle vertices on twelve, fourteen or sixteen sites respectively. For every binary colouring of the remaining vertices there is a history of $r-1$ disjoint swaps on surviving vertices. It is monochromatic except possibly for the last swap on sixteen sites. This concerns the history, not a further completion to the antipode.

Extend the colouring arbitrarily to the holes. Under a uniform permutation of the sites each cell of a fixed table has the uniform middle-layer law. Thus a table of $m$ cells meets at most $floor(m h / binom(2r,r))$ holes in some placement, where $h$ is the number deleted. This uses no independence.

On twelve sites $350 dot 5 < 2 dot 924$. Exclude the row and column of the possible hole from the search for a common start (choose either arbitrarily if there is no hole). The $9 times 34$ remaining cells have at least $34 dot 5 + 9 dot 17 - 9 dot 34 = 17$ common starts. Each arm can use its entire original line, which is intact. On fourteen sites $1225 dot 2 < 3432$, so an entire product survives.

On sixteen sites count both choices for the exterior pair together: $2450 dot 10 < 2 dot 12870$. One product is intact and the other misses at most one vertex. The six-swap history on the intact product has distinct endpoints. Swapping the exterior pair takes them to distinct vertices of the other product. At least one survives; reverse the history if necessary to finish there with the seventh swap. $square$

*Prescribed sites.* On sixteen sites, without deletions, fix any distinct $i,j$. The seven swaps can keep $i$ present and $j$ absent throughout. Indeed on the other fourteen sites take the six monochromatic swaps from a seven-set $X$ to $Y$. They share one site, so $Y$ is one swap from the complement of $X$ within the fourteen sites. Use that swap last, leaving the prescribed sites untouched.

In particular let $A,B$ be disjoint six-sets. Choose both $i,j$ in $A$. This single history avoids all twelve sets $A union U$ and $B union U$ for two-sets $U$ on the four remaining sites: the former contain both prescribed sites and the latter contain neither. $square$
