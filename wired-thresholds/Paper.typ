#set document(title: "Real thresholds of modular sums of tables on parities", author: "Daniel Berlin")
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
#let MOD = math.op("MOD")
#let rank = math.op("rank")
#let supp = math.op("supp")
#let field = math.bb("F")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Real thresholds of modular sums of tables on parities]

Daniel Berlin#footnote[Both lower bounds in Theorem 1 are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/wired-thresholds")[github.com/dberlin/random-agent-research/tree/main/wired-thresholds].] \
22 December 2026]

*Abstract.* Consider a real threshold of tests modulo six. Each test sums integer tables of bounded arity, each argument of a table being an arbitrary affine parity of the input. Computing divisibility of Hamming weight by five requires cost at least $n^(4\/3) exp(-O(sqrt(ln(n+2))))$. The cost counts each parity's support at every port of every distinct wired table, together with table-to-test incidences and the number of tests. The proof forces a column decoder by matching expectations exactly on opposite sides of the threshold. A correlation estimate allows its linear sketch to enter as a bounded weight, without enumerating the sketch values. We also bound the gap between uniform product fibers in $A_5$ for a binary phase of bounded degree times an odd-prime phase of bounded total Walsh read. Both arguments remove long parities together and retain independent coordinates for the short ones.

= The cost of a wired table

An affine parity of $n$ bits is a label $ell(x)=c+u dot x$ over $field_2$, of support size $|u|$ (Hamming weight). Fix an integer $d>=1$. A _wired table_ consists of an integer-valued function $T_j$ on $a_j<=d$ bits and an ordered tuple of labels $ell_(j 1),dots,ell_(j a_j)$. Its value is $t_j(x)=T_j(ell_(j 1)(x),dots,ell_(j a_j)(x))$. Tables are distinct if the truth tables or the wired tuples differ. Number the distinct wired tables once. Test $i$ has the form
$ g_i(x)=1{(b_i+sum_(e in E_i) c_e t_(j(e))(x)) mod 6 in S_i}, quad S_i subset.eq ZZ\/6 ZZ, $ <test>
where $E_i$ lists the incoming incidences, $j(e)$ is the source table, and the offset and coefficients are arbitrary integers. Membership concerns the residue of the whole sum. An arbitrary real affine function of $g_1,dots,g_F$ is compared to zero. All descriptions may depend on the length. Define
$ P=sum_j sum_(h=1)^(a_j) |supp ell_(j h)|, quad V=sum_(i=1)^F |E_i|, quad U=P+V+F. $ <cost>
Here $supp ell$ denotes the support of the linear part. Parallel incidences count with multiplicity; even a single incidence may have any integer coefficient. Several tests can use the same wired table without paying its ports again. Repeated ports within a tuple are paid separately.

*Theorem 1 (real thresholds).* For each fixed $d$ there is $B_d>0$ such that, for all sufficiently large $n$, every representation above computing $MOD_5(x)=1{5 divides |x|}$ exactly satisfies
$ U >= n^(4\/3) exp(-B_d sqrt(ln(n+2))) = n^(4\/3-o(1)). $ <main>
The same bound holds for testing whether the ordered product of $n$ permutations in $S_5$ is the identity, on valid inputs in any fixed injective constant-bit encoding. Here $n$ counts letters and the label supports are on the encoded bits.

This is not a wire lower bound for an arbitrary directed acyclic graph with sharing. For example let $ell$ be parity of all $n$ bits. The $n$ tables $T(ell,x_i)$ with $T(a,b)=a b$ contribute $n(n+1)$ to $P$. A circuit can supply their arguments with only $O(n)$ wires by computing $ell$ once. The distinction matters both when we count the tables that meet a cut and when we expand a character of several test sums.

*Proof idea.* Split the input into rows and columns. For tests of large fan-in record enough column information to determine each test as a function on the entire row cube. A collision between columns of different weight residues would allow two row distributions with identical means for all remaining tests at both columns. The resulting four expectations contradict strict separation, whatever the threshold weights. Thus the column information must determine weight modulo five.

Part of this information is a binary linear sketch, and the rest consists of residues modulo six. Expanding the decoder on both parts gives a first bound with exponent $5\/4$. Expanding only in the residues gives @main: a different bounded function of the sketch may multiply each character. Sections 2–5 give both arguments. Sections 6–8 use a related restriction on differences to treat products in $A_5$ directly, without reducing them to the cyclic subgroup of order five.

*Related work.* Krause and Pudlák \[1\] study threshold and modular gates at depth two. Here the modular tests have additional inputs computed by tables on parities. Conversely, the coprime modular lower bounds of Tomar \[2\] for two modular layers have a modular output gate, not an arbitrary real threshold. Bourgain \[3, Section 2\] uses powering and agreement of copies to lower the degree of a polynomial in a coprime exponential sum. We use that idea with different choices of free coordinates for different factors. A single parity can have full degree over an odd field, so the ordinary degree of the original exponent is not our parameter. The product-fiber proof combines Barrington's commutator construction \[4\] with the parity case of the interpolation method of Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola \[5\]. We give the needed special case in Section 6.

= What the columns must determine

Write $e_q(v)=exp(2 pi i v\/q)$ with an integer representative for residues. All logarithms denoted by $ln$ are natural. Addition of binary vectors means XOR. For a mask $u$ write $Z_u(x)=(-1)^(u dot x)$, also using a subset as its mask. On $m$ bits these functions form a basis over the reals, the complex numbers or any odd prime field: the sums of pairwise products are $2^m$ on the diagonal and zero off it. For an exponent $Q$ with values in an odd prime field define its _merged read_ by
$ Q(x)=sum_u c_u Z_u(x), quad W(Q)=sum_(u!=0, c_u!=0)|u|. $ <read>
Signs inside $Q$ are field elements. Equal masks are combined in that field before counting. Coordinates are the specified independent bits, not an arbitrarily chosen basis. Fixing bits cannot increase the read, since it restricts masks and may combine them.

*The cut.* Suppose $U<=n^2$. Choose $k$ coordinates of least total incidence in the port supports of @cost as row bits $x$, leaving $m=n-k$ column bits $y$. We use cuts with $k\/ln n -> infinity$ and $m>=n\/2$. The row coordinates have total incidence at most $P k\/n$ by averaging. Call a table touched if at least one of its ports reads a row bit. Record as $A y$ the column contribution to _every_ port of every touched table, placing constant offsets on the row side. This is a binary linear sketch of length $L<=d P k\/n$, since each touched table uses at least one row incidence. Even a purely column port matters: the product of a row bit with a column bit depends on that port as a function of the row.

Fix $0<eta<4^(-8)\/32$ and put $b=floor(eta k\/(4 ln 2))$. Call test $i$ heavy if $|E_i|>b\/d$, light otherwise. There are $H<=d V\/b$ heavy tests for large $n$. For each heavy test also record the residue $R_i(y)$ of the sum of its untouched terms, including the offset, modulo six. Write $R$ for this vector. Equal data $(A y,R(y))$ give identical heavy tests on every row.

*Lemma 2 (exact collision obstruction).* For sufficiently large $n$ along these cuts, if the representation computes $MOD_5$, then $(A y,R(y))$ determines $|y| mod 5$.

*Proof.* Suppose $y_0,y_1$ have equal data and distinct residues $r_0,r_1$ of their weights modulo five. At either column each light test is a function of at most $b$ affine row parities. Expand this function on its argument bits in the real Walsh basis and substitute the parities. Products of signs give signs up to constants, even for dependent arguments. The light tests at the two columns together therefore lie in the span of a list of at most $2 F 2^b <= exp(eta k)$ row signs, since $F<=n^2$ and $ln n=o(k)$.

We construct five row laws $nu_r$, supported on $|x| equiv r mod 5$, under which every listed sign has the same mean for all $r$. Form $J=floor(k\/16)$ disjoint ordered eight-tuples from the start of a uniform random permutation of the row positions. For a fixed mask, after revealing any preceding tuples at least half of the $N>=k\/2$ remaining mask entries are equal. The probability that the next eight all come from this class is at least
$ product_(j=0)^7 (N\/2-j)/(N-j) >= 4^(-8) $
for large $k$. Thus the probability of missing a constant tuple for some listed mask is at most $exp(eta k-4^(-8) J)<1$. Fix one layout for the whole list.

On tuple $j$ put ones at just the first $2 z_j$ positions, with $z_j in {0,1,2,3,4}$; unused bits are zero. Every sign ignores an entire variable $z_j$, since the tuple constant for its mask contributes an even sum. For $nu_r$ take independent uniform $z_j$ conditioned on $2 sum_j z_j equiv r mod 5$. After deleting any one variable the others are uniform for every $r$: each choice has exactly one completion. This proves the common-mean assertion.

Orient the real score $s$ so that it is strictly positive on yes inputs and strictly negative on no inputs. This is possible even for a weak threshold by moving it between the two finite sets of score values. Put $M_(i j)=avg_(nu_(-r_i)) s(x,y_j)$ for $i,j in {0,1}$. Contributions of heavy tests are independent of $j$, and those of light tests independent of $i$. Including the intercept gives
$ M_(0 0)+M_(1 1)-M_(0 1)-M_(1 0)=0. $
But rows on the diagonal always produce yes inputs, and off the diagonal always no inputs. The left side is strictly positive, a contradiction. $square$

*Lemma 3 (joint characters).* For every $lambda in (ZZ\/6 ZZ)^H$ one has
$ e_6(lambda dot R(y))=(-1)^(B(y)) e_3(Q(y)), quad deg_(field_2) B<=d, quad W(Q)<=2^d P. $ <mode>
Multiplication by any character of $A y$ preserves these bounds.

*Proof.* Take the character of the _residues_, not of the Boolean decisions in @test. In $lambda dot R$ each untouched table has a single multiplier modulo six, obtained by summing $lambda_i c_e$ over all its incidences in heavy tests. Expand that table once. The identity $e_6(v)=(-1)^v e_3(-v)$ separates the two fields. Modulo two a truth table has degree at most its arity by expanding the point indicators as products of bits or their complements. Affine substitution and addition preserve the degree bound, and a sketch character adds only an affine sign. Modulo three a table on $a_j$ bits is a sum of at most $2^(a_j)$ Walsh terms. Each term after substitution has mask the XOR of a subset of its label masks, of weight at most the sum over its ports. Offsets give scalars. Sum these bounds over distinct tables and merge to obtain @mode. $square$

= Two choices of free coordinates

We first give a correlation estimate allowing different linear changes of the free bits while keeping the active bits fixed. It will let us remove all long masks in one choice of coordinates and limit the degree of the others in another.

*Lemma 4 (conditional mean).* Let $x in field_2^s$ and $y in field_2^l$ be independent uniform vectors, allowing zero dimensions. For $j=1,dots,J$ let
$ y_j=L_j y+D_j x+c_j, quad f_j(x,y_j)=w_j(y_j) e_3(sum_(|I|<=r_j) q_(j I)(y_j) Z_I(x)), $
where $L_j$ is invertible, $r_j>=0$ is integral, the $q_(j I)$ are arbitrary trit functions, and $|w_j|<=1$. Let $chi$ be an affine binary sign, let all integers $a_i$ be nonzero modulo five, and put
$ f=e_5(sum_i a_i x_i) chi(x,y) product_j f_j(x,y_j), quad lambda=(1-cos(pi\/10))/(4^J 12^(sum_j r_j)). $
Then $|avg f|<=(1-lambda)^s$. With at least one factor the same bound holds for
$ N=avg_(y_1) |avg_x f(x,y_1)|, $ <norm>
where $f$ is expressed in the coordinates $(x,y_1)$.

*Proof.* Induct first on $J$, then, for $J>0$, on $r_1$, allowing the other degrees and dimensions to vary. Without factors the active means have moduli $|cos(pi a_i\/5)|$ or $|sin(pi a_i\/5)|$, at most $cos(pi\/10)$. Otherwise change variables to $v=y_1$. The pair $(x,v)$ is independent uniform and every other argument has the form $A_j v+C_j x+b_j$ with $A_j$ invertible. The transformed sign remains affine. It suffices to bound @norm.

If $r_1>0$, cube the inner complex mean without conjugation, keeping $v$ fixed. Jensen gives
$ N^3 <= avg_v abs(avg_(x^1,x^2,x^3) product_(h=1)^3 f(x^h,v)). $
Expose the set $S$ of coordinates where the three independent inputs agree and the ordered triples on its complement. Positions enter $S$ independently with probability $1\/4$; the unrevealed common bits $u$ on $S$ remain independent and fair. By triangle we may average the conditional norm over this exposure. In the first factor, terms supported wholly on $S$ occur three times and vanish in $field_3$. All other terms lose at least one active variable, so the new first degree is at most $r_1-1$. Its weight is $w_1(v)^3$.

For any other factor the three arguments are fixed translates of the same $A_j v+C_(j,S) u$. Their weights multiply and their exponents add, with the exposed signs absorbed into the coefficients. Thus they give _one_ factor of degree at most $r_j$, without any assumption of independence between arguments. The fifth slopes triple on $S$ and remain nonzero; the sign stays affine. Constant phases do not affect the modulus. Apply induction to the conditional norm in the same $v$ coordinates. The new parameter is $12 lambda$, so
$ N^3 <= avg_S (1-12 lambda)^(|S|)=(1-3 lambda)^s <= (1-lambda)^(3s). $

If $r_1=0$, the first factor depends only on $v$. Drop it inside the modulus and write $g$ for the remaining integrand. Before changing to any other free coordinates, square:
$ N^2 <= avg_v |avg_x g(x,v)|^2 = avg_h avg_(x,v) g(x,v) overline(g(x+h,v))
  <= avg_h abs(avg_(x,v) g(x,v) overline(g(x+h,v))). $ <square-chart>
Here $h$ is independent uniform, since the two active vectors in the square can be written $x,x+h$. The other arguments again differ by fixed translates. The fifth slopes double exactly on $supp h$ and disappear elsewhere up to a scalar. Fix the other active bits by triangle, that is, bound the modulus by the average of the moduli after fixing them. Now the inner mean in @square-chart is a _full_ mean in the remaining bits and $v$. Apply induction with one fewer factor and parameter $4 lambda$. Averaging over $h$ gives $N^2<=(1-2 lambda)^s<=(1-lambda)^(2s)$. Fixing a favorable $v$ before this square would not justify the change of coordinates. $square$

*Thinning rule.* Suppose masks of weight at most $t$ have total read at most $W$. Sample a prescribed set of candidate positions independently at rate $q$, and delete all sampled positions in any mask hit more than $R$ times. Conditional on sampling a given incident position, $R$ further hits have probability at most $binom(t,R) q^R <= (e t q\/R)^R$ by a union bound and $R! >= (R\/e)^R$ (integrate $ln x$). Thus on $M$ candidates some choice retains at least
$ q M - q W (e t q\/R)^R $ <thin>
positions, with at most $R$ in each mask. This counts deletions by incidences and needs no independence among the masks.

*Lemma 5 (two sections).* On $m>=1$ bits with $W(Q)=W<=m^2$, put
$ D_m=sqrt(ln(m+2)), quad t=max(1,ceil(4 W\/m)), quad R=ceil(4 D_m), quad q=e^(-4 D_m)\/t. $
There is a set $T$ of at least $m q\/2$ positions and two binary linear right inverses of projection onto $T$. The transpose of the first kills all masks in @read of weight greater than $t$. The second is coordinate inclusion and its transpose takes every remaining mask to weight at most $R$.

*Proof.* The masks heavier than $t$ number at most $W\/t<=m\/4$. Their common kernel has an information set $I$ of at least $3m\/4$ coordinates: choose independent columns of a basis matrix with basis vectors as rows, so projection of the kernel onto $I$ is bijective. Thin $I$ using @thin on the remaining masks. Since $R>=e$ and $4 R D_m>=16 ln(m+2)$, the loss is at most $q W(m+2)^(-16)<=q m\/4$. The kernel still projects onto the retained $T$, giving the first section by linear extension. The thinning gives the second. The sections may coincide. $square$

= Fifth-root estimates with and without a sketch

For $m>=1$ write $D_m=sqrt(ln(m+2))$ and set
$ Phi(m,W)=m^2/(m+W) exp(-alpha D_m), quad alpha=4+4 ln 12. $

*Theorem 6 (fifth roots).* Fix $d>=1$. On $m$ independent uniform bits let $B$ have binary degree at most $d$, let $Q$ be trit-valued of merged read at most $W$, and let all $a_i$ be nonzero modulo five. There exist $C_d,c_d>0$ such that
$ abs(avg_x w(A x)(-1)^(B(x)) e_5(sum_i a_i x_i) e_3(Q(x))) <= C_d exp(-c_d Phi(m,W)) $ <fifth>
for any binary linear map $A$ of rank at most $m\/4$ and any complex $w$ on its image with $|w|<=1$. In particular this holds without the weight, for every $m,W$.

*Differences.* Put $Delta_h f(x)=f(x) overline(f(x+h))$. For a subspace $K$ and any $v$ of modulus at most one constant on its cosets, Cauchy–Schwarz on the uniform random coset $C$ gives
$ |avg_x v(x) f(x)|^2 <= avg_C abs(avg_(x in C) f(x))^2
  = avg_(h in K) avg_x Delta_h f(x) <= avg_(h in K) abs(avg_x Delta_h f(x)). $ <coset>
Two independent points in the same random coset have the law $(x,x+h)$ for independent uniform $x$ in the cube and $h$ in $K$. Thus the weight disappears before differencing, even when it vanishes on some cosets. For $j>=1$, Jensen and repeated application of @coset with the full space and no weight for the subsequent shifts give
$ |avg v f|^(2^j) <= avg_(h_1,dots,h_j) abs(avg_x Delta_(h_j) dots Delta_(h_1) f(x)). $ <iter>
Only $h_1$ is constrained to $K$.

Each difference lowers positive binary degree by at least one by cancellation of leading monomials. It multiplies the coefficient of mask $u$ in an odd-field exponent by $1-Z_u(h)$, never moving the mask. A fifth slope disappears on an unflipped bit and otherwise doubles, up to a constant phase. We use the elementary tail bound $prob[X<=mu\/2]<=e^(-mu\/8)$ for a sum of independent indicators of mean $mu$: apply Markov to $2^(-X)$, whose expectation is at most $e^(-mu\/2)$ by the product formula.

*First proof without the sketch.* For affine $B$ and $W<=m^2$, use Lemma 5 (with the actual read). Write the input as $(u,y)$ on $T$ and its complement. The kernel section has the form $u |-> (u,M u)$. Hence all heavy masks depend only on $y+M u$, giving a degree-zero factor of Lemma 4. In coordinates with free argument $y$, light masks have active degree at most $R$, and fifth slopes on the complement give a weight of $y$. Lemma 4 bounds the modulus by
$ exp(-(1-cos(pi\/10)) |T|/(16 dot 12^R)) <= exp(-c Phi(m,W)) $
for an absolute $c>0$, by $t<=1+4W\/m$ and $12^R<=12 exp(4 D_m ln 12)$. For $W>m^2$ the unit bound suffices with an enlarged prefactor, since $Phi(m,W)<=1$.

For general $B$, take $d-1$ full independent shifts in @iter, or none for $d=1$. The surviving slope count $m'$ has mean $2^(1-d) m$ and is at least $2^(-d)m$ except with probability $exp(-Omega_d(m))$. Fix the inactive bits by triangle. The binary sign is affine and the read has not increased. Since $Phi(m',W)>=4^(-d) Phi(m,W)$ on good shifts, the affine bound applies. The exceptional probability is absorbed since $Phi(m,W)<=m$, and the fixed root changes only constants.

*Proof with the sketch.* It suffices to consider large $m$ and $W<=m^2$, since otherwise $Phi$ is bounded. Set $t=max(1,ceil(8W\/m))$. Adjoin to $A$ the at most $m\/8$ masks heavier than $t$; the resulting rank is at most $3m\/8$. Take $K$ to be the kernel of this enlarged map. The heavy phase times $w(A x)$ is a bounded function constant on its cosets. Use it as $v$ in @iter with $j=d$. The remaining $f$ contains only the binary sign, the fifth phase and the light trit terms. The sign becomes constant.

On an information set of $K$ of size at least $5m\/8$ the first shift is jointly uniform; the later shifts are unrestricted and independent. A slope there survives just when all $d$ shifts flip its coordinate. Except with probability $exp(-Omega_d(m))$, at least $2^(-d-2)m$ such slopes survive. Thin their positions by @thin with $q=e^(-4D_m)\/t$ and $R=ceil(4D_m)$. As in Lemma 5 the loss is at most $q W (m+2)^(-16)=o(m q)$, leaving at least $c'_d m q$ positions for some $c'_d>0$. These choices depend on the shifts, not on $x$.

Fix all other bits by triangle. In the surviving bits the trit has degree at most $R$ in their signs, and the fifth slopes are nonzero. Lemma 4 with one factor and no free bits gives an exponent of magnitude at least $(1-cos(pi\/10)) c'_d m q\/(4 dot 12^R)$, at least a constant depending only on $d$ times $Phi(m,W)$ since $t<=1+8W\/m$. Absorb the exceptional probability and take the $2^d$-th root as before. This proves @fifth without dividing by the probability of a sketch value. $square$

= Counting only the residues

We finish Theorem 1. For the cuts of Section 2, Lemma 2 gives a decoder for $e_5(-|y|)$ on $(A y,R(y))$. Extend it by zero on unrealized pairs. On each product of cyclic groups we use normalized Fourier coefficients: the coefficient of a character is the mean of the function times the conjugate character. Orthogonality and inversion follow by summing a geometric series in each coordinate. In particular every coefficient of a function bounded by one has modulus at most one.

*Counting all data: the five-fourths bound.* Take $k=ceil(sqrt(n))$ and suppose $U<=n^2$. Expand the decoder on $field_2^L times (ZZ\/6 ZZ)^H$, multiply by $e_5(|y|)$ and average. By Lemma 3 and the unweighted estimate of Theorem 6,
$ 1 <= 2^L 6^H C_d exp(-c'_d Phi(n,U)). $ <full-count>
Indeed $m>=n\/2$ and $m+W(Q)<=2^d(n+U)$ permit changing the constant. Here $L ln 2+H ln 6=O_d(U\/sqrt(n))$. If $U<n^(5\/4) exp(-B D_n)$, then eventually $n+U<=2 n^(5\/4) exp(-B D_n)$. Thus $Phi(n,U)>=n^(3\/4) exp((B-alpha)D_n)\/2$. For $2B>alpha$ this dominates the logarithm of the prefactor in @full-count. This proves $U>=n^(5\/4) exp(-B D_n)$ independently of the weighted estimate.

*Keeping the sketch as a parameter.* Now suppose $U<n^(4\/3)$, since otherwise @main holds. Take
$ delta=1\/(100d), quad k=floor(delta n^2/(n+U)). $
For large $n$, $delta n^2\/(2(n+U))<=k<=delta n$, so $k=Omega_d(n^(2\/3))$ and $m>n\/2$. This cut still satisfies Lemma 2, with
$ rank A <= L <= d P k\/n <= n\/100 <= m\/4, quad H <= d V\/b = O_d(U(n+U)\/n^2). $
At each fixed sketch value expand the extended decoder in the residue variables alone. This gives the pointwise identity
$ e_5(-|y|)=sum_(lambda in (ZZ\/6 ZZ)^H) w_lambda(A y) e_6(lambda dot R(y)), quad |w_lambda|<=1. $ <decoder>
It includes $H=0$, with just the trivial character. Multiplying by $e_5(|y|)$ and averaging over _all_ columns, apply @fifth and @mode separately to each term:
$ 1 <= 6^H C_d exp(-c'_d Phi(n,U)). $
There is no factor $2^L$. It is the bounded coefficient in @decoder that permits the coset square @coset, not a correlation bound on each cell of the sketch.

Since $Phi(n,U)>=n^(2\/3) exp(-alpha D_n)\/2 -> infinity$, the constant $ln C_d$ can be absorbed by half the negative exponent in magnitude. Taking logarithms and using the bound on $H$ yields
$ U(n+U)^2 >= c''_d n^4 exp(-alpha D_n). $
For $U<=n$ the left side is at most $4n^3$, impossible for large $n$. Otherwise it is at most $4U^3$. Taking cube roots and absorbing a fixed constant into $B_d$ proves @main.

*Permutation words.* Substitute at position $i$ the identity for bit zero and one fixed five-cycle for bit one. The product is the identity just when the weight is divisible by five. Every code bit becomes a constant, the corresponding input bit or its complement. No label support increases, and coinciding wired tables can be merged without increasing the incidence count. Thus both lower bounds transfer on valid codes alone. $square$

= Interpolation after restricting the odd-field degree

We next replace the fifth-root target by a parity of disjoint products. Here the residual odd-field degree can be logarithmic. To avoid an exponential loss in that degree we use a block interpolation argument. The following is the parity specialization of \[5, Lemma 3.2, Theorem 3.3 and Corollary 3.4(3)\]; we include the weighted descent of \[5, Sections 3.3–3.5\] in sign coordinates.

*Lemma 7 (parity interpolation).* Fix an odd prime $p$ and an integer $D>=1$. Put $a=(p-1)D$ and $ell=64a^2+1=2m+1$. Let $H$ be the parity bit of $J>=1$ disjoint blocks of $ell$ independent fair bits each, taken over all $J ell$ bits. For every polynomial $Q$ over $field_p$ of total ordinary bit degree at most $D$,
$ abs(avg (-1)^H e_p(Q)) <= (p\/2) 2^(-J). $ <interp>

*Proof.* On block $i$ let $s_i$ denote the parity sign in $field_p$. The functions $x^(A_i)$ and $s_i x^(A_i)$ for $|A_i|<=m$, with $x^(A_i)$ the squarefree bit monomial, form a basis. Indeed the low monomials span exactly the low Walsh signs by $Z_{j}=1-2x_j$ for singleton masks and $x_j=(1-Z_{j})\/2$. Multiplication by $s_i$ complements masks, filling the other half. Tensor these bases to write all functions as combinations of $x^A s^S$, where $A=(A_1,dots,A_J)$ and $s^S=product_(i in S)s_i$.

Let $Q_0$ be Boolean-valued of degree at most $a$. On its agreement set with $H$ one has, for each $j$,
$ s_j=(1-2Q_0) product_(i!=j) s_i. $ <replace>
Call block $i$ high if $|A_i|>m-2a$, low otherwise. Retain all basis elements with all blocks high. For other $A$, let $j$ be the first low block and retain just the elements with $j in.not S$. These elements span all functions on the agreement set.

To prove this assertion substitute @replace in a discarded element, cancel sign squares, and expand the degree-$a$ multiplier. In each term at most $a$ bit multiplications are needed. Reduce any overflow above degree $m$ in a block by its basis. The selected block $j$ stays at degree at most $m-a$; it may become high, but cannot overflow, so its deleted sign cannot return. Any term still discarded must have a different first low block, hence a change of status in some block.

Assign weight $2 sum_i |A_i|-(2a+1) |{i:|A_i|>m-2a}|$. Each bit multiplication raises weight by at most two, including idempotent and overflow reductions. A low-to-high change saves $2a+1$ from this upper bound. A high-to-low change requires overflow from degree $m$ followed by reduction from $m+1$ to at most $m-2a$; the saving in doubled degree is at least $2(2a+1)$, of which only $2a+1$ is lost by removing the high discount. Thus a still discarded term has weight change at most $2a-(2a+1)<0$. Induction on the finite set of weights proves the assertion, since unrestricted basis elements span after restriction.

Of the $2^(ell-1)$ block indices $A_i$, at most $2a binom(ell,m)$ are high. Their fraction is at most $4a\/sqrt(ell)<=1\/2$: the bound $binom(2m,m)\/4^m<=1\/sqrt(2m+1)$ follows inductively from $(2m+1)(2m+3)<=(2m+2)^2$, and the odd central probability is smaller. The retained fraction is at most $(1+2^(-J))\/2$. Dimension therefore bounds the agreement probability by this fraction; applying the same argument to $1-Q_0$ bounds the disagreement probability. It follows that $|avg (-1)^(H+Q_0)|<=2^(-J)$.

For $v in field_p$ use $Q_0=1-(Q-v)^(p-1)$, the indicator of $Q=v$ by Fermat's theorem. Its degree is at most $a$. Since $H$ is balanced, $|avg (-1)^H 1{Q=v}|<=2^(-J)\/2$. Multiply by $e_p(v)$ and sum over $v$ to get @interp. $square$

= Independent blocks after a constrained difference

For fixed $d>=1$ put
$ G(x)=xor.big_(j=1)^b product_(i=1)^(d+1) x_(j i), quad E(b,W)=b^2/((b+W) ln(b+2)). $
The bits are independent uniform. In particular $b$ counts blocks, not occurrences of bits in a representation.

*Theorem 8 (block correlation).* Fix $d>=1$ and an odd prime $p$. There are $C,c>0$ depending only on them such that for all $b>=1$, binary polynomials $B$ of degree at most $d$ and $field_p$-valued functions $Q$ of merged read at most $W$,
$ abs(avg_x (-1)^(G(x)+B(x)) e_p(Q(x))) <= C exp(-c E(b,W)). $ <cube>

*Proof.* We can assume large $b$ and $W<=b^2$, as otherwise $E(b,W)$ is bounded. Let $t=max(1,ceil(4W\/b))$. Take $K$ to be the common kernel of the at most $b\/4$ masks heavier than $t$. Remove their phase by @coset and take $d-1$ further full-space differences, as in @iter. The $2^d$-th power of the left side is bounded by the average modulus of the resulting means. The surviving odd-field masks have weight at most $t$ and read at most $W$. The binary contribution of $B$ is constant.

For a block of $G$, form the $d times (d+1)$ binary matrix of the shifts on that block. The differenced block monomial is affine, and its coefficient at bit $i$ is the determinant of the matrix with column $i$ deleted. Indeed the additive binary difference of order $d$ sums translates over all subsets of the shifts. Terms missing a shift cancel in pairs. To leave one variable one must assign the $d$ shifts bijectively to the other factors, giving the permanent, equal to the determinant in characteristic two. Thus a block has a nonzero linear coefficient exactly at full row rank.

Choose _one_ information set for $K$. It omits at most $b\/4$ bits, so at least $3b\/4$ whole blocks lie in it. On all these blocks jointly the entries of the first shift are independent fair bits. The remaining shifts are independent and free. Consequently the block matrices are independent, not merely uniform one at a time. By exposing successive rows the full-rank probability is
$ product_(i=0)^(d-1) (1-2^(i-d-1)) >= 1-sum_(i=0)^(d-1) 2^(i-d-1) >= 1\/2. $
By the tail estimate in Section 4, except with probability $exp(-Omega(b))$ at least $b\/8$ such blocks have full rank. Select one bit with nonzero coefficient from each of them, using only the shifts.

Put $R=ceil(64 ln(b+2))$. If $t>=R\/8$, apply @thin to these bits with $q=R\/(8t)$. The deletion term is at most $q W(e\/8)^R<=q b\/16$ for large $b$. Keep the resulting $s>=q b\/16$ bits and use degree $D=R$. If $t<R\/8$, keep all selected bits and use $D=t$. In either case fix all other bits by triangle. The binary sign is now parity on the retained bits up to a scalar, and every surviving mask is a product of at most $D$ factors $1-2x_i$, so the odd exponent has _total ordinary degree_ at most $D$.

Group these bits into $J=floor(s\/ell)$ blocks of length $ell=64(p-1)^2 D^2+1$, fixing the remainder. In the first case $s\/ell>=c_p b\/(t R)$ for a constant $c_p>0$. In the second it is at least $c_p b\/t^2$, which also suffices. Using $t<=1+4W\/b$ and $R=O(ln(b+2))$ shows $s\/ell>=c'_p E(b,W)$. Apply Lemma 7, or the unit bound when $J=0$. The floor costs at most a factor two in $2^(-J)$. Averaging, absorbing the exceptional probability using $E(b,W)<=b$, and taking the fixed root proves @cube. $square$

*Why the read hypothesis matters.* For each fixed $d$, $G$ itself has a depth-three circuit with $O_d(b)$ wires consisting solely of gates testing a nonzero sum modulo six, with constants. In each block expand AND as a trit in the Walsh basis, using at most $2^(d+1)$ terms. Compute each required parity by a gate with three copies of each input in its mask. Replace the sign of a parity bit $z$ by $1-2 z$. A second gate tests twice an integer lift of the resulting affine trit sum for nonzero residue modulo six. This gives AND exactly. Coefficients and offsets use multiplicities reduced to $0,dots,5$ and constant ones. A final gate on three copies of each block output computes their XOR. Thus small circuits of repeated modular layers do not automatically satisfy the phase bounds in Theorem 8.

= From block parity to product fibers

Let $U_z$ be uniform on words $w in A_5^n$ with ordered product $z$. A unary letter indicator tests one letter for membership in a subset of $A_5$; a unary letter sign is an arbitrary function of one letter into ${1,-1}$.

*Theorem 9 (product-fiber gap).* Fix $d>=1$ and an odd prime $p$. Let $B$ be a binary polynomial of degree at most $d$ in unary letter indicators. Let $Q$ be an $field_p$-linear combination of products of unary letter signs, with at most $W$ factor occurrences in total, counting repetitions. For $f=(-1)^B e_p(Q)$, all $n>=1$ and all $z,z' in A_5$,
$ abs(avg_(U_z) f-avg_(U_(z')) f) <= C exp(-c n^2/((n+W) ln(n+2))), $ <gap>
where $C,c>0$ depend only on $d,p$. Instead of counting factors it suffices that $Q$ have merged read at most $W$ on the independent bits after _every fixed_ masked projection described below.

*The projections.* Let $tau$ be a double transposition and $z$ any prefix element in $A_5$. Put $L=2^ceil(log_2(d+1))$ and $b=floor((n-1)\/L^2)$. Use $b$ independent blocks of $d+1$ bits. We construct a word beginning with $z$ and followed by a word of length $L^2$ for each block, with identity padding to length $n$. Each block word equals $tau$ if the bits are all one and the identity otherwise.

For this construction every element $v in A_5$ is a commutator $[a,c]=a c a^(-1)c^(-1)$ of even permutations. For a three-cycle invert it by swapping two cycle points and also the two spare points. For a five-cycle use the reflection fixing one point and swapping two pairs. In either case the resulting $a$ gives $[a,v^j]=v^(-2j)=v$ by choosing $-2j equiv 1$ modulo the odd order. For a double transposition work on its four points. Conjugation by a three-cycle permutes the three nonidentity elements of the Klein four group cyclically. Multiplying each conjugate by its original gives the third, so all three targets occur as commutators. The identity is immediate, and these exhaust the cycle types.

Take a balanced binary tree with $L$ leaves, using the block bits once and padding with true constants. At a leaf output the requested element on true and identity on false. To request $v=[a,c]$ at a node, request $a,c$ on the two subtrees and concatenate the two words and their inverses in commutator order. An inverse word reverses the letters and inverts each. This computes the conjunction since either identity child makes the commutator trivial. Length quadruples per level, giving $L^2$. Repeated occurrences in inverse words use the _same_ input bit. The entire product is $z tau^G$.

For each fixed choice of junctions $u_1,dots,u_(n-1) in A_5$, set $u_0=u_n=1$ and replace each letter by
$ w'_i=u_(i-1)^(-1) w_i u_i. $ <mask>
This preserves the product and completes the projection. For the alternative hypothesis in Theorem 9, take one such construction for each $z,tau$ and require the read bound for all its junction choices, on the original independent block bits.

*Proof of Theorem 9.* Each projected letter is constant or depends on one bit, also after @mask. Thus each indicator becomes affine binary, and each unary sign becomes a constant times a singleton sign or a constant. A product of signs XORs the masks. After merging, its contribution to the read is bounded by its factor count, so the first hypothesis implies the alternative. Apply Theorem 8 at each fixed mask. For large $n$, $b$ is between a positive constant depending on $d$ times $n$ and $n$, whence $E(b,W)>=c_d E(n,W)$. Bounded lengths, including $b=0$, are covered by enlarging the prefactor since the gap is at most two.

For any fixed unmasked word, independent uniform internal junctions make @mask uniform on its product fiber. Indeed each proposed output with the same product determines all junctions successively from the left, and the product condition gives the required final endpoint. Write $mu_z=avg_(U_z) f$. The block sign has bias $rho=avg (-1)^G=(1-2^(-d))^b$, since a block product is one with probability $2^(-d-1)$. Averaging the signed cube mean over the junctions therefore gives
$ avg_(x,u) (-1)^(G(x)) f(w'(x,u)) = (mu_z-mu_(z tau))/2 + rho (mu_z+mu_(z tau))/2. $
Its modulus is bounded by the fixed-mask estimate via triangle. The second term has modulus at most $rho<=exp(-2^(-d)b)$, so the desired gap follows for multiplication by $tau$.

Double transpositions generate $A_5$. A three-cycle is a product of two transpositions sharing a point; adjoining the same transposition on the two spare points to each factor gives two double transpositions with that product. Every even permutation is a product of three-cycles: pair its transpositions, cancel identical pairs, and split disjoint pairs by inserting a repeated connecting transposition between them. Hence any two elements are joined by a simple path of at most $|A_5|-1=59$ such steps. Sum the gaps along this path to prove @gap. $square$

= Lean formalization

`mod5_lower_bound` in `Representation.lean` and `permutation_lower_bound` in `Permutation.lean` prove both conclusions of Theorem 1. They start from the integer tables, affine ports, incidences, residue sets and a strict or weak real threshold. The permutation conclusion requires correctness only on encoded words. Neither theorem assumes a layout, a phase estimate or an asymptotic scale condition.

The machine proof uses a variant of the argument above. Group twelve row positions into four triples and choose one pair from each triple. For any binary character at least one of the $3^4$ choices agrees on all four pairs. `RowLaw.lean` counts layouts and obtains a common one for the light tests. `Wiring.lean` and `Modes.lean` derive the collision obstruction and combine the heavy incidences before charging the ports.

For the joint characters needed here, add every port of each long table to the sketch and choose a large set of free coordinates on which each remaining table depends on at most $r$ bits. After one kernel difference, `sixth_power_decay` in `Power.lean` takes six copies of the mean. Retain positions on which all six shifts vanish. Each sixth-root factor either cancels or loses an active position; each fifth-root slope on the retained positions survives unchanged. The fraction $1/64$ retained in expectation and the sixth root cost a factor $384$ per step in the decay rate. `wired_fifth` and `wired_four_thirds` in `Headline.lean` complete the estimate and the comparison of scales.

The more general mixed-field estimates, the independent five-fourths argument and the quantitative $A_5$ product-fiber result remain proofs on paper. `Basic.lean` proves the finite-group junction average and a reduction for the fiber gap.

= References

\[1\] Matthias Krause and Pavel Pudlák. #link("https://doi.org/10.1016/S0304-3975(96)00019-9")[_On the computational power of depth-2 circuits with threshold and modulo gates._] Theoretical Computer Science 174(1–2), 137–156, 1997.

\[2\] Tejasvi Singh Tomar. #link("https://arxiv.org/abs/2612.00720")[_Lower bounds for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of every depth._] arXiv:2612.00720, 2026.

\[3\] Jean Bourgain. #link("https://doi.org/10.1016/j.crma.2005.03.008")[_Estimation of certain exponential sums arising in complexity theory._] Comptes Rendus Mathématique 340(9), 627–631, 2005.

\[4\] David A. Barrington. #link("https://doi.org/10.1016/0022-0000(89)90037-8")[_Bounded-width polynomial-size branching programs recognize exactly those languages in $"NC"^1$._] Journal of Computer and System Sciences 38(1), 150–164, 1989.

\[5\] Eshan Chattopadhyay, Pooya Hatami, Chin Ho Lee, Shachar Lovett, Avishay Tal and Emanuele Viola. #link("https://arxiv.org/abs/2609.28839v2")[_Exponential correlation bounds for polynomials._] arXiv:2609.28839v2, 2026.
