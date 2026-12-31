#set document(title: "Quadratic gate lower bounds for binary and ternary scores", author: "Daniel Berlin")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let ac = $upright("AC")^0$
#let modgate(m) = $upright("MOD")_m$
#let rank = math.op("rank")
#let dist = math.op("dist")
#let wt = math.op("wt")
#let parity = math.op("PAR")
#align(center)[#text(size: 16pt, weight: "bold")[Quadratic gate lower bounds for binary and ternary scores]

Daniel Berlin

#text(size: 9pt)[#link("https://github.com/dberlin/random-agent-research/tree/main/vector-scores")[github.com/dberlin/random-agent-research/tree/main/vector-scores]]]

*Abstract.* One logspace-uniform, linear-wire #ac family requires quadratically many bottom gates for exact computation by an arbitrary Boolean function of one parity and logarithmically many ternary scores, over weighted modulo-three predicates, over conjunctions and disjunctions of literals. Any fixed polynomial number of middle gates may contribute to parity, and arbitrarily many others to the ternary scores. The same family works for every constant in the logarithmic bound, and in particular for all 62 nonconstant accepting sets of a single weighted modulo-six output. Auxiliary parity excludes constant columns of the output table. A restriction then separates three selected words. Two assignments of the third word give equal ternary vectors on a large rectangle, where a difference of Hamming-ball tests forces high binary rank. A second argument on a Hamming sphere allows any fixed number of binary scores, even without auxiliary parity. For logarithmically many binary scores, a larger selector gives a near-quadratic bound. The theorems are formalized in Lean, except logspace uniformity of the family.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/vector-scores")]

= Model and results

A *score* modulo $m$ is an integer affine combination of available bits, reduced modulo $m$. A #modgate($m$) gate tests membership of one such score in an arbitrary fixed set of residues. All coefficients, offsets and accepting sets may vary independently. Consider the following model on $N$ input bits.

- The bottom layer consists of $G$ AND or OR gates of arbitrary fan-in on literals.
- The middle layer consists of $S$ #modgate(3) gates on bottom outputs and input bits.
- The output is $A(p,t)$, where $p$ is one score modulo two and $t$ is a vector of $s$ scores modulo three. Each score may use middle outputs, bottom outputs and input bits. The table $A: bb(F)_2 times bb(F)_3^s -> {0,1}$ is arbitrary and costs nothing.

Allow constants, complemented signals, repetitions and sharing throughout. Complementation in a score is absorbed into the offset and coefficients by $not z=1-z$ on bits. Count gates, not uses. Let $S_o$ count just the middle gates whose combined coefficient in $p$ is odd. Logs are binary unless written $ln$.

*Theorem 1.* There is a single family $f_N$ computed by logspace-uniform constant-depth AND/OR/NOT circuits with $O(N)$ wires such that for every fixed $a,c>0$ and all sufficiently large $N$, every exact representation with
$ s<=c log N quad "and" quad S_o<=N^a $
has $G=Omega_(a,c)(N^2)$. There is no bound on the number of middle gates used only by the ternary scores.

More precisely, for $k>=4$ put $n=4^k$, $h=log n=2k$ and $N_k=2n+13h^3$. At every sufficiently large $N$, take $k$ with $N_k<=N<N_(k+1)$. For every integer $1<=d<=h$ we have the tradeoff
$ s<=d h/256 quad "and" quad G<=10^(-7)n^2/d quad ==> quad S_o>n^(5d). $
The family is independent of $d$. At $d=h$ this gives a quasipolynomial lower bound on $S_o$ with up to $floor(h^2/256)$ ternary scores and at most $10^(-7)n^2/h$ bottom gates.

*Corollary 2 (all masks modulo six).* For the same family, one #modgate(6) output over #modgate(3) gates over AND/OR gates of literals needs $G+S=Omega(N^2)$, simultaneously for all $2^6-2=62$ nonempty proper output accepting sets. With any fixed polynomial bound on the number of middle gates having odd output multiplicity, the bottom layer alone needs $Omega(N^2)$ gates.

*Proof.* The residues modulo two and three determine a residue modulo six uniquely. Reduce the output affine combination in both fields and give the table the desired value at each pair. This uses one ternary score and counts precisely the odd middle multiplicities in $S_o$. Apply Theorem 1; for the total gate bound either $S_o>N^2$ or take $a=2$. The two constant masks cannot compute the family either, since toggling one auxiliary bit toggles the answer. #h(1fr) $square$

*Related bounds.* For #modgate(6) over #modgate(3) computing nonconstant Hamming-weight residue tests with fixed modulus coprime to six, Tomar \[T, Remark 3.4 and Theorem 3.44\] treats the six cyclic length-three masks separately from the others. The constant-column step below has a direct precedent in his Remark 3.4: the ternary sum has degree at most two, and the degree-four indicator of a monochromatic column must vanish. We use auxiliary parity to obtain this conclusion for vector fibers after restricting an additional nonlinear layer. Tanaka's submission \[Ta, Theorem 1.2 and Corollary 1.4\] gives exponential bounds for all masks in the depth-two setting, even with arbitrary contribution tables on affine ternary forms. Its collision argument uses switched copies. Here two assignments of a selected word collide on a rectangle, on which we compare binary ranks.

The order of layers matters. Williams \[W, Theorem 8\] treats an odd output modulus and inner product modulo two. Tomar \[T, Theorem 7.1\] treats modular inner product with an eliminable output accepting set: in the product of prime-power residue spaces one can successively delete monochromatic coordinate slices until a coordinate is empty. These results allow AND/OR layers *above* a bank of gates. We use a different target, allow an AND/OR layer *below* the modulo-three gates, and impose no condition on the output table. The bound is for exact computation in the stated model, not approximation or unrestricted constant-depth modular circuits.

= The family

At scale $k$ let $m=8h^2$ and $L=h^3$. A bank of $n$ sites is partitioned consecutively into $sqrt(n)$ groups of $sqrt(n)$ sites each. Each site has a value bit and a separate mask bit. Each group produces the OR of the ANDs of its value and mask pairs. An address of $k$ input bits selects one of these group outputs, indexed from zero. Three lists of $m$ addresses give three words $X,Y,Z$ from the *same* bank. Addresses may repeat. With $L$ more input bits $u$ the function is
$ f = parity(u) ⊕ bold(1)[wt(X ⊕ Y ⊕ Z)<=m/16]. $
Here $parity$ is parity, $⊕$ is bitwise addition modulo two and $wt$ denotes Hamming weight. The length is $2n+3m k+L=N_k$. For $N_k<=N<N_(k+1)$ use the first $N_k$ inputs and ignore the others; below $N_4$ use zero. Eventually $2n<=N<12n$.

*Wires.* Compute the masked group outputs once with $O(n)$ wires. For each address, test equality to each possible group index by a conjunction of literals, AND with the corresponding group output and OR the results. This costs $O(m k sqrt(n))$ wires in all. Form the $m$ three-bit XORs by constant-size Boolean operations per position.

To count the XOR bits and, separately, the auxiliary bits, put $b=ceil(sqrt(h))$ and $w=ceil(log(b^6+1))$. Use two complete trees of fan-in $b$ and height six, padding the inputs by zeros, since $b^6>=h^3>=m$. Each node supplies its count in $w$ bits. Tabulate addition of $b$ such counts modulo $2^w$ by AND minterms on $b w$ bits and an OR per output bit. No reachable sum wraps around. Use the low bit of the auxiliary count and compare the other count with $m/16$ by a final truth table; XOR the results. Each node uses $O(b w 2^(b w))$ wires, and the two trees together have $O(b^6)$ nodes. Since $b w=O(sqrt(h) log h)=o(h)$, the counting cost is $n^(o(1))$. All depths are bounded by absolute constants, and the total wire count is linear.

*Uniformity.* A deterministic transducer on $1^N$ counts $N$ and finds the scale by successive integer comparisons. The parameters, including $b,w$ computed by testing successive squares and powers of two, fit in $O(log N)$ bits. Number gates by tuples giving their type and the relevant indices: site, group, word and address position for selection; tree, level, node, minterm and output position for counting. Each tuple has constantly many fields and needs $O(log N)$ bits, including the $b w$-bit minterm. Enumerate these tuples and their wires by nested counters. For selection, group membership and the signs in an address comparison are read from binary indices. In a tree the children of node $i$ have indices $b i$ through $b i+b-1$ on the next level, starting indices at zero. To decide the outgoing wires of a minterm, scan its $w$-bit blocks with a $w$-bit modular accumulator. Padded leaves and high bits of actual leaves are constants. The final comparison table uses just a $w$-bit counter. Thus the circuit descriptions can be printed in logarithmic work space. No uniformity is required of the competing circuits.

= Excluding constant columns

Fix a sufficiently large length, an integer $1<=d<=h$ and an exact representation. Pin padding bits to zero. Assume
$ s<=d h/256, quad G<=10^(-7)n^2/d. $
All size estimates below hold uniformly over this range of $d$. Simplify repeated or contradictory literals and write each bottom OR as a complemented AND of negated literals. A *half-free restriction* independently leaves a designated bit free with probability $1/2$, and otherwise pins it to a fair bit. A conjunction containing $a$ distinct designated variables avoids a falsifying pin with probability $(3/4)^a$.

*Lemma 3.* There is a fixing of all auxiliaries such that on all remaining inputs the output is $p ⊕ g(t)$ for a single function $g:bb(F)_3^s -> {0,1}$.

*Proof.* Apply a half-free restriction to the auxiliaries alone. With probability tending to one at least $L/3$ remain free, by the variance bound for a binomial variable. With probability at least $1-G(3/4)^w$ every surviving bottom uses at most $w=8h$ free auxiliaries: each gate originally using more than $w$ must avoid a falsifying pin to survive. This failure bound tends to zero since $4(3/4)^8<1$. Fix both properties, writing $D>=L/3$ for the number free. No other inputs have been set in choosing these properties.

Hold all nonauxiliary bits fixed arbitrarily. As functions of the $D$ free bits over $bb(F)_3$, bottom outputs have degree at most $w$. A Boolean predicate on one ternary residue interpolates to a polynomial of degree at most two. Thus every ternary top score has degree at most $2w$, including direct inputs and skips. For each vector $v$ the indicator of its fiber is
$ P_v=product_(i=1)^s (1-(t_i-v_i)^2), quad deg P_v <= 4s w=32s h<=d h^2/8<=L/8<D/2. $
If the column $A(0,v), A(1,v)$ is constant, then $P_v$ vanishes on one of the two parity classes: the selected words are fixed, and auxiliary parity flips the required output.

Over $bb(F)_3$ the characters $chi_U(z)=product_(i in U)(1-2z_i)$, for $U subset.eq {1,dots,D}$, form a basis of functions on the Boolean cube. Indeed the invertible change of basis from $1,z_i$ to $1,1-2z_i$ in each coordinate preserves the filtration by degree. Reduce powers using $z_i^2=z_i$ first. A function of degree below $D/2$ therefore involves only characters with $abs(U)<D/2$. Multiplying by full parity in sign form takes $chi_U$ to the character of the complement, giving only indices of size greater than $D/2$. On a function supported on one parity class this multiplication acts by a scalar $plus.minus 1$. The two expansions force that function to be zero.

Consequently no constant column can be reached, for any of the nonauxiliary assignments. On every other column $A(p,v)=p ⊕ A(0,v)$. Take $g(v)=A(0,v)$ and pin the remaining auxiliaries to zero. #h(1fr) $square$

= Selecting three separated words

Put $ell=8d h<=m$ and $r=ell/16$, an integer since $h$ is even.

*Lemma 4.* After Lemma 3 there is a further restriction leaving three independent words $X,Y,Z$ of length $ell$, with every bottom gate depending on at most one word. The target on these words is
$ c ⊕ bold(1)[wt(X ⊕ Y ⊕ Z)<=r] $
for a constant bit $c$.

*Proof.* Use a half-free restriction on the $n$ value bits, leaving all masks and addresses unset. On the set $W$ of free sites form a simple graph: join any two whose values occur together in a surviving bottom. Later pins cannot introduce such a pair. A gate involving $a$ values contributes at most $binom(a,2)(3/4)^a$ expected edges. This is below three: for $a>=2$ the ratio of successive terms is $3(a+1)/(4(a-1))$, giving the maximum at seven and eight. By Markov's inequality we may require at most $12G$ edges (automatic for $G=0$), while retaining $abs(W)>=n/3$ since the size condition holds with probability tending to one. Write $E$ for the edge count.

Let $eta=10^(-4)/d$ and $D$ be the sites in $W$ of degree at most $eta abs(W)$. There are at most
$ 2E/(eta abs(W)) <= 72G/(eta n) <= 0.072 n $
excluded sites, so $M=abs(D)>=n/4$. We first select two lists of $2ell$ sites each in $D$, with all $4ell$ groups different and no edge across the lists. The extra sites will let us retain enough choices for the third word.

Draw $2ell$ independent uniform sites of $D$ with replacement. Let $T$ count sites of $D$ adjacent to none of the draws and $d_v$ denote degree inside $D$. By convexity,
$ bb(E) T = sum_(v in D) (1-d_v/M)^(2ell) >= M(1-2E/M^2)^(2ell) >= (n/4)(1-eta)^(2ell). $
Here $2E/M^2<=384 dot 10^(-7)/d<eta$. For $0<=x<=1/2$, $-log(1-x)<=2x$ by convexity, so the last quantity is at least $n^(1-32d eta)/4$. The probability of a repeated group is at most $binom(2ell,2)sqrt(n)/M$. Since $T<=M$, excluding these draws costs at most $binom(2ell,2)sqrt(n)=o(n^0.9)$ in expectation, uniformly since $ell<=8h^2$. Thus some list $X'$ in distinct groups has at least $n^0.9$ common nonneighbors. Remove its groups, losing at most $2ell sqrt(n)$ sites. Since every group has at most $sqrt(n)$ sites, we can choose $Y'$ of size $2ell$ in distinct remaining groups among those nonneighbors.

The sum over $W$ of the numbers of neighbors in $X' union Y'$ is at most $4ell eta abs(W)$ by the degree cutoff. At least half of $W$ therefore have at most $8eta ell$ such neighbors. Choose $ell$ sites uniformly without replacement from each list, independently between lists. For each of these good sites of $W$, each draw conditional on previous avoidance has at most $8eta ell$ forbidden choices among at least $ell+1$ remaining choices. The expected number of good sites having no neighbor in either final list is at least
$ (abs(W)/2)(1-8eta)^(2ell) >= n^(1-256d eta)/6 > (3ell+2)sqrt(n) $
for all sufficiently large $n$, since $d eta=10^(-4)$. Fix a choice attaining at least this expectation. Removing the $2ell$ selected groups leaves more than $(ell+2)sqrt(n)$ such sites. We can take $ell$ of them in distinct groups for the third word and two more in distinct spare groups. Edges within a word are harmless.

Set masks to one just at the $3ell$ chosen sites and the two spare sites, and zero elsewhere. Pin the spare values to zero and one respectively and pin every unused free value. In each list address the corresponding $ell$ chosen groups first. Of the $m-ell$ remaining positions use $(m-ell)/16$ triples of addresses giving $(0,0,1)$ and fill the rest with $(0,0,0)$, repeating the spare groups. This adds exactly $(m-ell)/16$ to the XOR weight, so the threshold becomes $r$. No bottom mixes two words, since any such pair would be an edge. The constant $c$ is the pinned auxiliary parity. #h(1fr) $square$

= A collision of ternary vectors

Put $q=3^s<=n^(d/128)$ and $B={0,1}^ell$. We will use $q+1$ assignments to $Z$, one more than there are possible ternary vectors. To choose them, let $V(a)$ denote the volume of a Hamming ball of radius $a ell$ for $0<a<=1/2$ with $a ell$ integral. Under independent bits of bias $a$, every point of weight at most $a ell$ has probability at least $a^(a ell)(1-a)^((1-a)ell)$. Thus
$ V(a) <= 2^(ell H(a)), quad H(a)=-a log a-(1-a)log(1-a) <= a log(e/a), $
where the last inequality uses $-(1-a) ln(1-a)<=a$. In particular $H(1/8)<5/8$ and $H(1/16)<11/32$, since $log e<3/2$. We have
$ q V(1/8) <= n^(d/128+5d) < n^(8d) = 2^ell. $
Hence we may choose $C_0,dots,C_q$ successively in $B$ at pairwise distances greater than $2r$: the excluded balls cannot cover the cube. Their radius-$r$ balls are disjoint. The choices are used only in the proof, not the construction.

Call the assignment $Z=C_j$ mode $j$, and write $p_j,t_j$ for the scores at that mode as functions of $X,Y$. With $dist$ denoting Hamming distance, Lemmas 3 and 4 give
$ F_j(X,Y)=bold(1)[dist(X ⊕ Y,C_j)<=r], quad c ⊕ F_j(X,Y) = p_j(X,Y) ⊕ g(t_j(X,Y)). $
A rectangle is a product $U times V$ in $B times B$; side densities are measured in $B$.

*Lemma 5.* Two distinct modes $i,j$ have $t_i=t_j$ throughout a rectangle of both side densities at least $rho=q^(-3)$. On that rectangle the binary matrix $F_i ⊕ F_j$ has rank at most $2S_o+1$.

*Proof.* By separation, each middle gate at mode $j$ has the form
$ H_j(X,Y)=P(a(X)+b(Y)+c_j) $
where the argument is in $bb(F)_3$, $P$ is a fixed Boolean predicate there and $a,b$ do not depend on $j$. Regarding $P$ as a quadratic or lower degree polynomial over $bb(F)_3$, the difference $P(z+c_i)-P(z+c_j)$ is affine in $z$. Hence for each pair there are vector-valued functions $alpha,beta$ such that
$ t_i(X,Y)-t_j(X,Y)=alpha(X)+beta(Y). $
Indeed this holds for each transformed middle signal, and any direct signal contributes at most a constant to the difference.

At every $(X,Y)$ two of the $q+1$ vectors agree since there are just $q$ possible values. Averaging over unordered mode pairs gives a fixed pair agreeing on at least $1/binom(q+1,2)>=q^(-2)$ of the inputs. Its agreement set is the disjoint union over $v in bb(F)_3^s$ of
$ {X:alpha(X)=v} times {Y:beta(Y)=-v}. $
One rectangle has area fraction at least $q^(-3)$, so neither side density is smaller. On it $F_i ⊕ F_j=p_i ⊕ p_j$.

Now work over $bb(F)_2$. For each middle gate, the difference $H_i ⊕ H_j$ has at most three candidate rows, indexed by $a in bb(F)_3$. Their sum is zero: at each column the two translates of $P$ each run through all three values of the argument once. Thus the rank is at most two, even if only some rows occur. Only gates counted in $S_o$ matter. All skips and offsets together contribute a constant matrix to the parity difference, of rank at most one. Subadditivity gives the bound. #h(1fr) $square$

= Rank on large rectangles

*Lemma 6.* For any distinct $i,j$ and any rectangle of side densities at least $rho=q^(-3)$, the binary rank of $F_i ⊕ F_j$ there is at least $n^(21d/4)/(4q^3)$ for all sufficiently large $n$.

*Proof.* Put $delta=rho/2$. First we show that $F_i$ takes the value one somewhere on every rectangle of side densities at least $delta$. Translate the row set by $C_i$ under XOR, obtaining a set $T$ of density at least $delta$. For uniform $Z in B$ put $D=dist(Z,T)$, the minimum distance to a point of $T$, and $mu=bb(E)D$. For $u>=0$,
$ Pr[D-mu>=u] <= exp(-2u^2/ell), quad Pr[D-mu<=-u] <= exp(-2u^2/ell). $
Indeed expose the fair bits in order and track the conditional expectation of $D$. Changing one bit changes distance by at most one, so each increment conditional on the past is equally likely to be $a$ or $-a$ for some $0<=a<=1/2$. Its exponential moment at $lambda$ is $cosh(lambda a)<=exp(lambda^2/8)$ by the power series. Iterating and applying Markov's inequality with $lambda=plus.minus 4u/ell$ gives both bounds.

Since $Pr[D=0]>=delta$, the lower tail gives $mu<=sqrt(ell ln(1/delta)/2)$. Our constants give
$ ln(1/delta)=ln(2q^3)<=ln 2 + 3d h (ln 3)/256 < d h/64 = ell/512 $
eventually, since $3 ln 3 < 4$ and $d h>=h$. Thus $mu<ell/32=r/2$ and $Pr[D>r]<=exp(-ell/512)<delta$. Some point of the column set lies within $r$ of a translated row. This proves the asserted intersection. The two balls are disjoint, so at this point $F_i ⊕ F_j=1$ as well.

On the given rectangle, fewer than $delta 2^ell$ columns can be identically zero: otherwise those columns and the given rows contradict the intersection property. There are consequently at least $delta 2^ell$ nonzero columns. Each row has support at most $2V(1/16)<=2n^(11d/4)$. Choose a basis from the rows. Its supports together must cover every nonzero column, since a coordinate vanishing on the basis vanishes on the row space. Hence
$ rank_(bb(F)_2)(F_i ⊕ F_j) >= (delta 2^ell)/(2 n^(11d/4)) = n^(21d/4)/(4q^3) $
on the rectangle. #h(1fr) $square$

*Proof of Theorem 1.* Apply Lemmas 3 and 4 under the tradeoff hypotheses, then use Lemma 6 on the rectangle from Lemma 5. We get
$ 2S_o+1 >= n^(21d/4)/(4q^3) >= n^((21/4-3/128)d)/4 > 2n^(5d)+1 $
for all sufficiently large lengths, uniformly for $1<=d<=h$. This proves the tradeoff.

For fixed $a,c>0$ choose an integer $d>=max(1,a,512c)$. Eventually $d<=h$ and $N<12n<=n^2$, so $c log N<=d h/256$ and $N^a<=n^(2a)<n^(5d)$. The tradeoff forces $G>10^(-7)n^2/d>=10^(-7)N^2/(144d)$. #h(1fr) $square$

The two field arguments serve different purposes. Ternary degree controls the columns reached while auxiliary parity is still free, and later makes a mode difference separate into a row term and a column term. Binary rank is used only after a collision cancels the arbitrary function of the ternary vector. No low binary degree of a modulo-three predicate is required.

= Several binary scores

The auxiliary parity argument is specific to one binary score. A different collision test works with arbitrarily many binary scores and needs no auxiliary parity at all. The bound below keeps the same family and uses only the restriction in Lemma 4: pin all auxiliaries arbitrarily before that proof. We retain the one-score argument because it gives a larger exponent at the stated word length and applies to any sparse family meeting large rectangles after separation.

Let the free output table have $b$ binary scores and $s$ ternary scores, with arbitrary independent coefficients and the same skips as before. For each middle gate $g$ let $v_g in bb(F)_2^b$ be its vector of binary coefficients. Let $S_i$ count gates with $i$th coefficient nonzero, and $S_(union)$ count gates with $v_g!=0$. Write
$ I=sum_(T : (v_g)_(g in T) " independent") 2^abs(T), quad B=product_(i=1)^b (2 S_i+1), $
including the empty set in the sum. Independence is over the binary field; different gates remain distinct indices.

*Theorem 7.* For every sufficiently large length and every $1<=d<=h$, if $G<=10^(-7)n^2/d$, then
$ 2^b 3^(2s) min(I,B) >= (32/17)^(d h/2). $
In particular when $1<=b<=d h/128$ and $s<=d h/128$ we have $S_(union)>b n^(2d/(5b))$. Thus for any fixed number of binary scores, any fixed logarithmic bound on the ternary dimension and any fixed polynomial bound on $S_(union)$, one still needs $Omega(N^2)$ bottom gates. There is no charge for gates with zero binary coefficient vector in this statement.

*Proof.* Use $ell=8d h$, $r=ell/16$ and the three independent words of Lemma 4. Use as modes all $r$-subsets $U$ of the coordinate set, by setting $Z$ to the indicator of $U$. For two modes $U,V$, write $M_(U V)(x,y)$ for the bit indicating equality of their *entire* score vectors at the same pair $(x,y)$. We compare two bounds on the fraction of ones on its diagonal.

*Rank upper bound.* As in Lemma 5, equality of the ternary vectors is a disjoint union of at most $3^s$ rectangles. Its indicator has binary rank at most $3^s$. Equality in binary coordinate $i$ is one plus the mode difference, of rank at most $2S_i+1$ since the extra one merges into the constant term. Entrywise multiplication multiplies rank upper bounds: expand each matrix as a sum of rank-one matrices and distribute. This proves $rank M_(U V)<=3^s B$, here and below over $bb(F)_2$.

For the alternative bound let $D_g$ be the binary mode difference of gate $g$, of rank at most two. Equality in all binary coordinates is the predicate $bold(1)[sum_g v_g D_g=c]$, where $c$ accounts for the skips. Regard it first as a Boolean function of formal bits $D_g$. In its multilinear expansion over $bb(F)_2$, the coefficient on a set $T$ is the parity of the number of subsets $J subset.eq T$ with $sum_(g in J) v_g=c$. Indeed, summing evaluations over all subsets of $T$ counts each proper submonomial an even number of times. If the vectors indexed by $T$ are dependent, toggling a fixed nonempty zero-sum subset pairs all solutions. Only independent sets remain. Substituting the matrices, each monomial has rank at most $2^abs(T)$. Thus
$ rank M_(U V)<=3^s min(I,B). $

*Diagonal restriction.* Put $D=U without V$. Fix the same values outside $D$ for both words. For distinct $x,y$ on this subcube, the support of $x ⊕ y$ is a nonempty subset of $D$, of some size $a$. The distances to the two centers are $r-a$ and $r+a$. The outputs differ, so their joint scores cannot agree. The restricted matrix is diagonal and has at most $rank M_(U V)$ ones. Averaging over the common outside assignment yields
$ Pr_(x) [M_(U V)(x,x)=1] <= 3^s min(I,B) 2^(-abs(U without V)). $
This includes $U=V$, when the subcubes are singletons.

*Collision lower bound.* Choose $U,V$ independently and uniformly on the shell. At every fixed diagonal input the scores take at most $2^b 3^s$ values. By Cauchy–Schwarz the sum of squared frequencies is at least $1/(2^b 3^s)$. Meanwhile, fixing $U$ and counting subsets of its intersection with $V$ gives
$ bb(E)_V 2^abs(U inter V)=sum_(j=0)^r binom(r,j) binom(r,j)/binom(ell,j) <= (1+r/ell)^r, $
since a prescribed $j$-set is included with probability at most $(r/ell)^j$. Combining the estimates and using $abs(U without V)=r-abs(U inter V)$ proves the first assertion.

*Consequences.* The logarithm of the right side exceeds $(29/64)d h$ since $32^32>2^29 17^32$. If $S_(union)<b$, then $I<=3^(S_(union))$, which cannot suffice in the specified range. Otherwise use $x=b/(2S_(union))<=1$ to obtain
$ I<=sum_(j=0)^b 2^j binom(S_(union),j)<=x^(-b)(1+2x)^(S_(union))<=(2e S_(union)/b)^b. $
If $S_(union)<=b n^(2d/(5b))$, the logarithm of the left side is at most
$ (2/5+(1+2log 3+log(2e))/128)d h < (29/64)d h, $
a contradiction. For fixed $b>=1$, $s<=c log N$ and $S_(union)<=N^a$, choose a fixed integer $d>max(5a b,256c,1)$. Eventually $b<=d h/128$ and $N<n^2$, so the bottom gate bound follows as before. The case $b=0$ follows by adding a dummy zero binary score. #h(1fr) $square$

= Growing score budgets and the cost of separation

*Corollary 8.* A second single logspace-uniform linear-wire #ac family has the following property. For any fixed $a,c>0$, if $S_(union)<=N^a$, $b<=c log N$ and $s<=c(log N)^2$, exact computation requires $G=Omega_(a,c)(N^2/log N)$. In particular this applies to arbitrary Boolean combinations of $O(log N)$ weighted #modgate(6) predicates on a shared polynomial-size middle layer.

*Proof.* Use the same construction with $m=8h^3$, threshold $m/16$, and no auxiliary bits. The length is $2n+12h^4$ before padding. Start at $h>=8$, and use height eight instead of six and $w=ceil(log(b_0^8+1))$ for counting, where $b_0=ceil(sqrt(h))$. The earlier wire and printer bounds still hold. Lemma 4 now works for $1<=d<=h^2$: the only changes are $ell<=8h^3$, still polynomial in $h$, and the larger number of filler positions. In particular the two powers of $n$ in the common-neighbor estimates do not change because $d eta$ is constant. Theorem 7 uses no auxiliary bits, so its inequality applies throughout this range.

For large lengths, $log N<=2h$. Thus
$ b+2s log 3+sum_(i=1)^b log(2S_i+1) <= 2c h+8c h^2 log 3+2c h(2+2a h). $
Choose $d=ceil(C h)$ for a sufficiently large fixed $C=C(a,c)$ so the right side is less than $(29/64)d h$. This choice eventually lies in the permitted range. Theorem 7 forces $G>10^(-7)n^2/d$, as desired. #h(1fr) $square$

*Proposition 9 (a limitation of the restriction).* Given the three words *directly*, their XOR weight on $ell$ positions can be recovered by a free output table using at most
$ 2ell/(t-1)+2 log t $
binary scores and at most $12^t$ weighted modulo-three gates per score, for every power of two $t>=2$. No conjunctions or ternary scores are needed.

*Proof.* Write $t=2^p$. Split the positions into leaves of length at most $t-1$, using $ceil(ell/(t-1))$ leaves. Merge adjacent pairs for $p$ levels, supplying a zero child for any unpaired node. At level $j$ put $u=t/2^j$. The table recovers $floor(W/u)$ for each node of weight $W$. At leaves it is zero. At a merge the parent quotient is $2(Q_1+Q_2)+delta$, where $Q_1,Q_2$ are the known child quotients at scale $2u$ and $delta in {0,1,2,3}$ by adding the remainders. Supply the two weight bits of significance $u$ and $2u$. They specify the quotient modulo four and thus determine $delta$. At level $p$ the quotients are exact weights, which the table sums. The number of supplied bits is at most $2 sum_(j=1)^p ceil(ell/(2^j(t-1)))$, giving the claim.

A weight bit of power-of-two significance $k$ is the degree-$k$ elementary symmetric polynomial of the XOR bits over the binary field: compare coefficients of $z^k$ in $(1+z)^W$ using $(1+z)^(2^i)=1+z^(2^i)$. Expand the XORs. For any resulting monomial on $k$ bits $a_i$ use
$ product_(i=1)^k a_i = limits(⊕)_(J subset.eq {1,dots,k}) bold(1)[sum_(i in J) a_i equiv 2k+1 quad (mod 3)]. $
A zero input pairs the subsets with opposite membership of that index. On all ones the three parities of subset counts by size modulo three have a unique zero at $2k mod 3$: at $k=1$ they are $(1,1,0)$, and each new vector is the old vector plus its cyclic shift, moving the zero back one position.

After collecting repetitions each predicate uses at most one bit from each of at most $K=t/2^(j-1)$ positions, with a fixed residue for that score. There are at most $sum_(i=0)^K binom(2^j t,i) 3^i$ choices. At $j=1$ bound this by $3^t 2^(2t)$. At $j>=2$ the weighted binomial estimate as in Theorem 7 gives at most $(3e 2^(2j-1))^(t/2^(j-1)) <= (24e)^(t/2)<12^t$, since the logarithm decreases with $j>=2$. #h(1fr) $square$

For $ell=8h^2$, even a small fixed positive multiple of $h$ binary scores therefore suffices with polynomially many middle gates: take $t$ a large enough constant times $h$ rounded up to a power of two. This is *not* an implementation of the addressed function. It shows why the cost of obtaining the words matters.

#heading(numbering: none)[Formal proof coverage]

Theorem 1, Corollary 2, Theorem 7, Corollary 8 and Proposition 9 are proved in Lean 4 with Mathlib, with no added axioms and no cited hypotheses. `Headline.lean` collects the statements and prints their axioms.

*Model and families.* `Model.lean` defines the model of Section 1 as `Rep`: bottom AND or OR gates on literals, middle predicates of affine forms modulo three, any number of binary and ternary scores with independent coefficients on middle outputs, bottom outputs and inputs, and a free table. `Rep6` is the single weighted #modgate(6) output. `Family.lean` defines the two families as `spec1.famN` and `spec2.famN`, with the input order values, masks, addresses, auxiliaries. With at least one score, `exists_budget_rep` gives an exact representation with no middle gates, allowing an unrestricted bottom layer. `exists_single_score` and `exists_mod6` include the one-score and nonconstant-mask cases.

*Circuits.* `spec1_ac0` and `spec2_ac0` give constants $C$ and depth 25 such that for every $N$ an explicit AND/OR circuit on literals, with gates in levels, computes the family with at most $C N$ wires (`AC0Model.lean`, `AC0Circuit.lean`, `AC0Family.lean`). The formal circuit uses counting trees of height eight and fan-in a power of two between $sqrt(h)$ and $2sqrt(h)$ for both families, and the constant $C$ is very large, since it also covers small scales.

*Uniformity.* `Printer.uniform_transducer` fixes one program per family, before the unary input length. `Printed` and `Executes` describe a finite run of the gate and port counters with a write-only output tape. `Fits` bounds the binary register widths, including the scale search, packed minterm, scan and child indices, by a constant times the bit length of $N+1$. `Describes` compares declarations and signed wires as sets, as in the circuit model. Below the first scale the tape declares just a nullary OR. The model uses integer arithmetic and mixed-radix indexing, not Turing machine transition tables.

*Theorem 1.* `theorem1_tradeoff` is the tradeoff for every $k>=400$, every $N_k<=N<N_(k+1)$ and every $1<=d<=h$: if $256 s<=d h$ and $10^7 d G<=n^2$ then $S_o>n^(5d)$. `theorem1` states that for all real $a,c>0$ there are $N_0$ and $delta>0$ such that for $N>=N_0$, $s<=c log N$ and $S_o<=N^a$ imply $G>=delta N^2$; the proof takes $delta=10^(-7)/(144 d)$. `corollary2` gives $G+S>=delta N^2$ for every accepting set, and `corollary2_bottom` the bound on $G$ alone when the number of middle gates of odd output multiplicity is at most $N^a$. `corollary2_const` shows that a constant accepting set does not compute the family for $N>=N_4$, using `spec1_famN_not_const`.

*Theorem 7 and Corollary 8.* `theorem7` is the inequality $2^b 3^(2s) min(I,B)>=(32 slash 17)^(d h slash 2)$ for $k>=200$ and $1<=d<=h$ under $10^7 d G<=n^2$; `joint_core` is the same statement for arbitrary word length and auxiliary count, as used for the second family. `theorem7_union` gives $S_(union)>b n^(2d slash (5b))$, and `theorem7_quadratic` the bound $G>=delta N^2$ for a fixed number $b>=0$ of binary scores. `corollary8` gives $G>=delta N^2 slash log N$ for the second family. `SharedMod6.scores_eval` splits the weighted residues into binary and ternary scores on the same bank of middle gates. `corollary8_mod6` gives the resulting shared-bank bound.

*Proposition 9.* `proposition9` in `Prop9.lean` states, for $t=2^p>=2$, that there is a representation on the $3 ell$ bits of three directly given words with no bottom gates and no ternary scores, at most $2 ell slash (t-1)+2p$ binary scores and at most $12^t$ middle gates of nonzero coefficient in each score, whose vector of binary scores determines the weight of the bitwise sum. The four steps of the proof are `choose_two_pow_odd`, `prod_eq_subset_tests`, `merge_step` and `gate_count_bound` in `Prop9Lemmas.lean`. `proposition9_pruned` bounds the total number of middle gates by the number of binary scores times $12^t$. For $ell=8h^2$, `proposition9_polynomial` gives at most $epsilon h$ scores and $(2^h)^A$ middle gates for each fixed $epsilon>0$ and all sufficiently large $h$.

*Ingredients.* `aux_fixing` is Lemma 3 and `three_words_literal` is Lemma 4, with an injection of the free bits and constant values everywhere else. `rectangle_rank` states Lemma 6 directly for arbitrary separated centers and dense sides. `Rep.exists_circuit` passes from a restricted representation to the separated form used by `Circuit.separated_ball_bound` (Lemmas 5 and 6 in finite form) and `Circuit.shared_sixteenth_bound`. `hammingVolume_sixteenth`, `hammingVolume_eighth` and `ball_hit` are the volume and concentration estimates, and `union_bound_of_cost` is the numerical step of Theorem 7.

The formal proofs of Lemmas 3 and 4 differ from the text in three places, without changing any statement. The half-free restrictions are counted, and the two events are combined by one linear expectation, so that no concentration of the number of free bits is used. In Lemma 4 the lists $X',Y'$ have $3 ell$ sites and the final lists are arbitrary sublists of at least $ell$ sites, cut down to $ell$. The intermediate constants are different: the pair count is at most $(56 slash 3) dot 10^(-7) n^2 slash d$ on at least $5n slash 12$ free sites. The spare group with output zero is a group with all masks zero.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[W\] R. Williams. #link("https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf")[Communication and circuit complexity consequences of Fourier matrix rigidity]. December 13, 2026.

\[T\] T. S. Tomar. #link("https://arxiv.org/html/2612.00720v7")[Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth]. arXiv:2612.00720v7, 2026.

\[Ta\] T. Tanaka (sponsor and submitter). #link("https://hexagonmath.org/pdf/2612.06662v1")[Exponential lower bounds for depth-two modular circuits with arbitrary accepting sets]. Hexagon 2612.06662v1, 2026.
]
