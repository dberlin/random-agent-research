#set document(title: "Three layers of composite modular gates need nearly quadratic wires for the word problem of A5", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let MOD = math.op("MOD")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Three layers of composite modular gates need nearly \ quadratic wires for the word problem of $A_5$]

Daniel Berlin \ 21 December 2026]

*Abstract.* Fix a modulus $m >= 2$. A circuit with at most three layers of $MOD_m$ gates that decides any nonconstant property of the product of $n$ elements of the alternating group $A_5$ has at least $c n^2 \/ (log n)^alpha$ wires, where $alpha = 1 + 2 log_(1+sqrt(2)) 2 = 2.57...$ and $c > 0$ depends only on $m$. Gates of the two lower layers may have arbitrary accepting sets and arbitrary weights, wires may skip layers, and the output gate tests one residue. The bound still holds when every input wire carries an arbitrary function of $d$ letters, for all $d <= (log_2 n - 17) \/ log_2 576$, with $c$ divided by $6 d^2 24^d$, and it holds for the word problem of every group that contains $A_5$, in particular for $S_5$. For fixed $d$ a refinement of the argument replaces $alpha$ by $1 + log_(1+sqrt(2)) 2 approx 1.79$. More generally, for every finite group $G$ it holds for every property that is not constant on some coset of the last term of the derived series of $G$; the other properties are properties of a word over a solvable group. For an explicit Boolean function of $N$ bits, three layers of $MOD_6$ gates need at least $c N^2 \/ log N$ wires, while four layers suffice with $27 N$ wires. For general circuits of three layers of composite modular gates the known wire lower bound is $delta n lambda_2 (n)$, with $lambda_2$ the iterated logarithm, proved for AND and $MOD_q$ by Chattopadhyay, Goyal, Pudlák and Thérien \[1, Theorem 3\]. The new bounds concern three layers only and separate no complexity classes. All of these results are formalized in Lean. The bound for every non-solvable group is proved there relative to two cited results, Thompson's classification of the minimal simple groups (with Suzuki's description of the Suzuki groups) and the Hasse bound; the label classes of the small simple groups of Proposition 16(a) are verified there from explicit elements, the groups $M_(11)$, $"PSU"(3,3)$ and $"Sz"(8)$ being given by explicit generating permutations whose groups are proved there to have the orders $7920$, $6048$ and $29120$.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/depth-three-wires")]

= Wire bounds for three modular layers

Circuits built only from gates that count modulo a fixed composite number are among the weakest models for which no strong lower bounds are known. A $MOD_m$ gate sums its inputs modulo $m$ and outputs one bit depending on the residue. For a prime power $m$ such circuits compute only functions of bounded degree, see Section 7. For $m$ with two distinct prime factors, for example $m = 6$, only slightly superlinear lower bounds on the number of wires are known, even at depth two \[5, Section 1\].

The word problem of $A_5$ asks whether a product $w_1 w_2 dots.c w_n$ of group elements is the identity. By Barrington's theorem \[2\] it is complete for $"NC"^1$, and so is the word problem of $S_5$. Allender and Koucký \[3\] measure circuits by their number of wires and show that these word problems reduce to themselves at smaller lengths by linear-size circuits \[3, Proposition 3.4\]. As a consequence \[3, Corollary 4.3\], a lower bound of $n^(1+epsilon)$ wires for the word problem of $S_5$ against constant-depth circuits of modular gates, with one $epsilon > 0$ valid for _every_ constant depth, would separate that class from $"NC"^1$. They remark \[3, Section 1.2\] that for the formula evaluation problem, which is also complete for $"NC"^1$, no superlinear bound seemed to be known against depth-$d$ circuits of $MOD_q$ gates when $q$ has two distinct prime factors, and they pose as a challenge \[3, Section 9\] lower bounds of the form $n^(1+1 \/ sqrt(d))$ for depth-$d$ circuits of $MOD_6$ gates and an explicit function.

For general circuits of $MOD_m$ gates with composite $m$, the known wire bound is that of Chattopadhyay, Goyal, Pudlák and Thérien \[1, Theorem 3\]: depth $d+1$ requires $delta n lambda_d (n)$ wires for AND and for $MOD_q$ with $q$ coprime to $m$, where $lambda_1 (n) = floor(log_2 n)$ and $lambda_(d+1)$ counts how often $lambda_d$ must be iterated to reach $1$. At depth three this is $n$ times the iterated logarithm. Recent papers still describe the state of the art for general circuits with composite moduli as slightly superlinear \[4, Section 1\], \[5, Section 1\]; much stronger bounds are known for restricted circuits, for example symmetric ones \[5\].

This paper proves nearly quadratic wire bounds for three layers. The bounds do not grow with the depth and they say nothing at depth four, so no class separation follows from them. At depth three they exceed the $n^(1+1\/sqrt(3))$ of the challenge above; the challenge itself, which asks for all depths, remains open.

*The model.* Inputs are words $w in G^n$ over a finite group $G$, or bit strings. A circuit has bottom gates, middle gates and one top gate. Every gate $g$ has a _residue_ $r_g in ZZ_m$, the sum of the values arriving on its incoming wires. There are three kinds of wires.

- An _input wire_ enters any gate and carries $phi(w)$, where $phi$ is an arbitrary function into $ZZ_m$ that depends on at most $d$ positions of the input. We call such wires $d$-local. For $d = 1$ the wire reads one letter. A wire carrying a constant is $0$-local.
- A wire from a bottom gate $g$ enters a middle gate or the top gate and carries $psi(r_g)$ for an arbitrary function $psi : ZZ_m -> ZZ_m$.
- A wire from a middle gate $g$ enters the top gate and carries $psi(r_g)$, again with $psi$ arbitrary.

The output is the bit $[r_"top" != a]$ for a fixed $a in ZZ_m$, or its negation. The _size_ is the number of wires. Parallel wires are counted separately.

This contains the usual circuits of depth three. A gate with accepting set $A subset.eq ZZ_m$ is obtained by letting its outgoing wires carry the indicator of $A$; gates of the two lower layers may thus have arbitrary accepting sets, and different wires leaving one gate may even use different sets and weights. A gate counting modulo a divisor $m'$ of $m$ is obtained by multiplying its incoming values by $m\/m'$. Only the output gate is restricted: it compares its residue with a single value. Section 7 discusses this restriction.

*Theorem 1.* For every $m >= 2$ there are $c > 0$ and $n_0$ such that for all $n >= n_0$ the following holds. Let $f : A_5 -> {0,1}$ be nonconstant. Every circuit of depth at most three over $ZZ_m$ with $1$-local input wires that computes $f(w_1 w_2 dots.c w_n)$ for all $w in A_5^n$ has at least
$ c dot n^2 / (log_2 n)^alpha, quad alpha = 1 + 2 log_(1+sqrt(2)) 2 = 2.5728... $
wires. One can take $c = 1 \/ (16384 dot 96^alpha dot ceil(log_2 m))$.

Let $N_0 = 1$, $N_1 = 2$ and $N_(j+2) = 2 N_(j+1) + N_j$ be the Pell numbers. Put
$ ell'(m, d) = 4^d (ceil(log_2 m)(d+1) + d) dot d dot 2 N_d 2^d <= 6 ceil(log_2 m) d^2 24^d. $

*Theorem 2.* For every $m >= 2$ there is $n_0$ such that for all $n >= n_0$ and all $d >= 1$ with $2^17 dot 576^d <= n$ the following holds. Let $f : A_5 -> {0,1}$ be nonconstant. Every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 dots.c w_n)$ for all $w in A_5^n$ has at least
$ n^2 / (16384 dot 96^alpha dot ell'(m,d) dot (log_2 n)^alpha) $
wires.

So an input wire may carry an arbitrary table on $d$ letters at the cost of one wire, and the bound stays above $n^(2 - o(1))$ for $d = o(log n)$. Theorem 1 is the case $d = 1$, with a slightly better constant.

*Corollary 3.* Let $m >= 2$ and $d >= 1$. There are $c > 0$ and $n_0$ such that for every $n >= n_0$, every group $G$, every homomorphism $phi : A_5 -> G$, every $t in G$ and every $f : G -> {0,1}$ for which $g |-> f(t phi(g))$ is nonconstant on $A_5$: every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 dots.c w_n)$ for all $w in G^n$ has at least $c n^2 \/ (log_2 n)^alpha$ wires.

For $G = S_5$ the hypothesis says that $f$ is not a function of the sign of the permutation; a function of the sign is a parity of $n$ bits. The corollary also covers $A_r$ and $S_r$ for $r >= 5$ and every group containing a copy of $A_5$.

The second result separates three layers from four with a function of bits. Let $h >= 2$. For $N$ input bits put
$ k = 4 ceil(9 ceil(log_2 N) \/ 16), quad b = floor((N-1) \/ ((h+1) k)). $
Name the first $1 + (h+1) k b$ bits $s$, then $x_(i j)$, then $u_(l i j)$, for $i < k$, $j < b$ and $l < h$; the remaining bits are ignored. The _block function_ is
$ F_N^((h)) = s xor and.big_(i < k) [ xor.big_(j < b) x_(i j) = xor.big_(j < b) product_(l < h) u_(l i j) ]. $
For $h = 2$ it compares, in each of $k approx 9/4 log_2 N$ blocks, a parity of $b$ bits with an inner product of two vectors of $b$ bits.

*Theorem 4.* (a) For all $m >= 2$ and $d >= 1$ there are $c > 0$ and $N_0$ such that for $N >= N_0$ every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $F_N^((d+1))$ has at least $c N^2 \/ log_2 N$ wires. One can take $c^(-1) = 48 (d+2)^2 dot 256 dot 4^d (ceil(log_2 m)(d+1) + d) d$.

(b) For all sufficiently large $N$ there is a circuit computing $F_N^((2))$ that consists of four layers of gates, each of which outputs $1$ exactly when the number of ones among its incoming wires is not divisible by $6$, with every wire going from one layer to the next, and with at most $27 N$ wires. Wires from the constant $1$ are allowed and counted.

In particular, strictly layered circuits of three layers of such $MOD_6$ gates need $c N^2 \/ log_2 N$ wires for $F_N^((2))$, by (a) with $d = 1$. The construction gives $(79\/3 + o(1)) N$ wires. Three layers suffice with $O(N^(13\/4))$ wires (Proposition 10), so the function is not hard for depth three for a trivial reason.

*Constant-depth preprocessing.* Section 5 shows that the bound of Theorem 2 survives a layer of unbounded AND and OR gates of constant depth and polynomial size _below_ the three modular layers: the number of wires of the modular part is still $n^(2-o(1))$ (Theorem 12).

*Other groups.* Section 6 replaces $A_5$ by other groups. The bound passes from a group to every extension of it by a solvable normal subgroup, to every finite group built from groups that have it, and from a perfect subgroup to a group in which the conjugates of that subgroup generate enough (Theorem 13). It holds for every finite group whose nonabelian composition factors have it (Theorem 15), with the necessary restriction that the property computed is not already a property of a word over a solvable quotient. Every nonabelian finite simple group has it, because it contains a subgroup that maps onto $"PSL"(2,q)$, $"PSL"(3,3)$ or a Suzuki group, and for these groups the set of labels used for $A_5$ has an analogue (Proposition 16). So every finite group has the bound (Corollary 17).

*How the proof works.* The input is restricted to a family of words indexed by a label $x in {0,1}^k$ and by $h = d+1$ _buffers_ $z_1, dots, z_h$. The word evaluates to one of two group elements according to whether $x$ equals a vector of generalized inner products of the buffers. If the circuit has few wires, one can choose where the bits of $x$ sit so that few wires read them (_row wires_). The bottom gates touched by row wires are made independent of the buffers by fixing the residues of their remaining wires; since each of those wires misses a whole buffer, the buffers satisfying this form a large cylinder intersection, and by the discrepancy bound of Babai, Nisan and Szegedy \[6\] such a set still realizes nearly all labels. On this set every middle gate has a residue of the form $alpha(x) + beta(z)$. The top residue, as a matrix indexed by labels $x$ and by the labels of the buffers, is then a sum of few products of a function of the row and a function of the column over $ZZ_m$, and it is nonzero exactly on the diagonal. A counting argument shows that such a matrix has few rows. The engine is stated as Theorem 5; Theorems 1, 2 and 4(a) are instances. Section 8 gives every letter of the word its own buffers and obtains the consistency between letters that read the same bit of $x$ from a set of cells on which the labels take every pattern; this lowers the exponent of the logarithm to $1 + log_(1+sqrt(2)) 2 = 1.79...$ for fixed $d$ (Theorem 20).

= The engine

Let $Omega$ be any set of inputs. In this section a circuit is as in Section 1, except that an input wire may carry an arbitrary function $Omega -> ZZ_m$. Write $ell = ceil(log_2 m)$, and let $M$ be the number of wires from middle gates to the top gate.

Fix $h >= 2$, $k$ and $q$. A _label_ is $x in {0,1}^k$. A _party_ is $z_l in {0,1}^([k] times [q])$, and $z = (z_1, dots, z_h)$. Fix a set of _live_ places in $[k] times [q]$; the other places are _dead_. The _label of_ $z$ is
$ lambda(z)_i = xor.big_(j : (i,j) "live") product_(l <= h) z_l (i,j). $

*Theorem 5 (engine).* Let $omega(x, z) in Omega$ be a family of inputs and let $R$ be a set of input wires such that

+ the value of every wire in $R$ on $omega(x,z)$ does not depend on $z$;
+ for every input wire $e in.not R$ there is a party $l(e)$ such that the value of $e$ on $omega(x,z)$ depends neither on $x$ nor on $z_(l(e))$;
+ the top residue on $omega(x,z)$ differs from $a$ if and only if $x = lambda(z)$.

Let $n_"dead"$ be the number of dead places, $T = 2^(h-1)$ and $a_0 >= 0$. If
$ T(T-1)(ell h abs(R) + k) + n_"dead" <= (a_0 + 1) q $
then
$ 2^k <= (1 + sum_(i <= a_0) binom(k, i)) dot ell dot (m M + 2). $

The proof uses two lemmas.

*Lemma 6 (cylinder intersections).* Let $P$ be a finite set, $h >= 1$, $T = 2^(h-1)$, and let $z = (z_1, dots, z_h)$ range over $({0,1}^P)^h$. For $l <= h$ let $phi_l$ be a function of $z$ with values in ${-1,0,1}$ that does not depend on $z_l$. For $M subset.eq P$,
$ abs(sum_z product_(l <= h) phi_l (z) dot (-1)^(sum_(p in M) product_l z_l (p)))^T dot T^abs(M) <= 2^(abs(P) h T) dot (T-1)^abs(M). $

*Proof.* Write $Z = {0,1}^P$ and $F_M (z) = (-1)^(sum_(p in M) product_l z_l (p))$. For $h = 1$ the function $phi_1$ is a constant of absolute value at most $1$ and $sum_(z_1) F_M (z_1)$ is $abs(Z)$ if $M = emptyset$ and $0$ otherwise. This is the claim, as $T - 1 = 0$.

Assume the claim for $h$ parties and consider $h+1$ parties $z_0, z' = (z_1, dots, z_h)$. Since $phi_0$ does not depend on $z_0$, the sum equals $sum_(z') phi_0 (z') G(z')$ with $G(z') = sum_(a in Z) Psi(a, z') F_M (a, z')$ and $Psi = product_(l >= 1) phi_l$. By the Cauchy–Schwarz inequality its square is at most
$ abs(Z)^h sum_(z') G(z')^2 = abs(Z)^h sum_(a, a' in Z) S(a,a'), quad S(a,a') = sum_(z') Psi(a,z') Psi(a',z') F_M (a,z') F_M (a',z'). $
Now $F_M (a,z') F_M (a',z') = F_(M(a,a')) (z')$, where $M(a,a') = {p in M : a(p) != a'(p)}$ and on the right $F$ refers to the $h$ parties $z'$. For fixed $a, a'$ and $l >= 1$ the function $phi_l (a, dot) phi_l (a', dot)$ has values in ${-1,0,1}$ and does not depend on $z_l$. By the induction hypothesis, with $T = 2^(h-1)$,
$ abs(S(a,a'))^T <= abs(Z)^(h T) ((T-1)/T)^abs(M(a,a')). $
By the power mean inequality, $(sum_(a,a') abs(S(a,a')))^T <= abs(Z)^(2(T-1)) sum_(a,a') abs(S(a,a'))^T$. For a real $t$, the sum $sum_(a,a') t^abs(M(a,a'))$ factors over the coordinates $p in P$: a coordinate outside $M$ contributes $4$ and a coordinate of $M$ contributes $2 + 2t$. With $t = (T-1)\/T$ this gives $abs(Z)^2 ((2T-1)\/(2T))^abs(M)$. Altogether the $2T$-th power of the original sum is at most
$ abs(Z)^(h T) dot abs(Z)^(2(T-1)) dot abs(Z)^(h T) dot abs(Z)^2 ((2T-1)/(2T))^abs(M) = abs(Z)^((h+1) 2T) ((2T-1)/(2T))^abs(M), $
which is the claim for $h + 1$ parties. $square$

For $h = 2$ this is Lindsey's lemma for the inner product. In general it is the bound of \[6\] for the generalized inner product, here with a subset $M$ of the coordinates and in a form with integer exponents.

*Lemma 7 (diagonal matrices).* Let $K$ be a finite commutative ring, $Lambda$ a finite set, and let $u_i, v_i : Lambda -> K$ for $i in I$. If the matrix $D(x,y) = sum_(i in I) u_i (x) v_i (y)$ is nonzero on the diagonal and zero elsewhere, then $2^abs(Lambda) <= abs(K)^abs(I)$.

*Proof.* For $A subset.eq Lambda$ let $s_A = (sum_(y in A) v_i (y))_(i in I) in K^I$. Then $sum_i u_i (x) s_A (i) = sum_(y in A) D(x,y)$, which is $D(x,x) != 0$ if $x in A$ and $0$ otherwise. Hence $s_A$ determines $A$, and there are $2^abs(Lambda)$ sets $A$. $square$

The diagonal entries need not be units, and they may differ from row to row. Over a field the lemma is the statement that a diagonal matrix has full rank. Over $ZZ_6$ the hypothesis that the diagonal is the _nonzero_ part matters: by a construction of Grolmusz \[7\], matrices over $ZZ_6$ that vanish exactly on the diagonal can have very low rank.

*Proof of Theorem 5.* By adding $-a$ to the top residue we may assume $a = 0$. Fix a label $x^0$. For an input wire $e in.not R$ write $nu_e (z)$ for its value on $omega(x, z)$, which by (2) does not depend on $x$.

_A popular fibre._ Let $B$ be the set of bottom gates entered by at least one wire of $R$, so $abs(B) <= abs(R)$. For $g in B$ and a party $l$ let $F_(g,l) (z)$ be the sum of $nu_e (z)$ over the input wires $e in.not R$ that enter $g$ and have $l(e) = l$. By (2), $F_(g,l)$ does not depend on $z_l$. The map $z |-> (F_(g,l) (z))_(g in B, l <= h)$ takes at most $m^(h abs(B))$ values, so there is $z^*$ such that the set
$ E = {z : F_(g,l) (z) = F_(g,l) (z^*) "for all" g in B, l <= h} $
has at least $2^(h k q) \/ m^(h abs(B))$ elements. Moreover $E = inter.big_l E_l$, where $E_l$ is defined by the equations with index $l$ and does not depend on $z_l$.

_Many labels on the fibre._ Let $Lambda = lambda(E) subset.eq {0,1}^k$. For $S subset.eq [k]$ let $chi_S (y) = (-1)^(sum_(i in S) y_i)$ and $t_S = sum_(z in E) chi_S (lambda(z))$. We have $chi_S (lambda(z)) = F_(M_S) (z)$ in the notation of Lemma 6, with $P = [k] times [q]$ and $M_S$ the set of live places $(i,j)$ with $i in S$. If $abs(S) > a_0$ then $abs(M_S) >= (a_0+1) q - n_"dead" =: A$. Lemma 6, applied with the indicators of the sets $E_l$, gives
$ abs(t_S)^T dot T^A <= 2^(h k q T) (T-1)^A. $
Since $(T\/(T-1))^(T-1) >= 2$ for $T >= 2$ and $A >= T(T-1)(ell h abs(R) + k)$ by hypothesis, $(T\/(T-1))^A >= 2^(T (ell h abs(R) + k)) >= (m^(h abs(B)) 2^k)^T$. Hence $abs(t_S) dot 2^k <= 2^(h k q) \/ m^(h abs(B)) <= abs(E)$ for all $S$ with $abs(S) > a_0$. For the other $S$ we use $abs(t_S) <= abs(E)$. For every $y in {0,1}^k$,
$ 2^k dot abs({z in E : lambda(z) = y}) = sum_(S subset.eq [k]) chi_S (y) t_S <= (sum_(i <= a_0) binom(k,i) + 1) abs(E), $
and summing over $y in Lambda$ gives $2^k <= (sum_(i <= a_0) binom(k,i) + 1) abs(Lambda)$.

_Splitting the residues._ Let $z in E$. For $g in B$ the residue of $g$ on $omega(x,z)$ is the sum of the values of its wires in $R$, which by (1) depend only on $x$, and of $sum_l F_(g,l) (z) = sum_l F_(g,l) (z^*)$. So it is a function of $x$ alone. A bottom gate outside $B$ has only wires outside $R$, so its residue is a function of $z$ alone. Consequently every wire entering a middle gate or the top gate from below carries a function of $x$ alone or a function of $z$ alone. Therefore, for $z in E$, every middle gate $v$ has residue $alpha_v (x) + beta_v (z)$, and the top residue is
$ tau(x) + sigma(z) + sum_(e = 1)^M psi_e (alpha_(v(e)) (x) + beta_(v(e)) (z)), $
where $e$ runs over the wires from middle gates to the top, $v(e)$ is the source of $e$ and $psi_e$ its function.

_The diagonal._ For every $y in Lambda$ choose $z^y in E$ with $lambda(z^y) = y$, and let $D(x,y)$ be the top residue on $omega(x, z^y)$ for $x, y in Lambda$. By (3), $D(x,y) != 0$ exactly when $x = y$. By the previous display,
$ D(x,y) = tau(x) dot 1 + 1 dot sigma(z^y) + sum_(e=1)^M sum_(r in ZZ_m) [alpha_(v(e)) (x) = r] dot psi_e (r + beta_(v(e)) (z^y)), $
a sum of $m M + 2$ products. Lemma 7 gives $2^abs(Lambda) <= m^(m M + 2) <= 2^(ell (m M + 2))$, so $abs(Lambda) <= ell (m M + 2)$. $square$

*Local wires.* In the applications the family $omega(x,z)$ is described position by position. Every position of the input is of one of three kinds: a _constant_; a _row position_ in one of $rho$ _slots_, which for a chosen _offset_ $r < rho$ holds a function of one bit of $x$ if its slot is $r$ and a constant otherwise; or a _buffer position_ that holds a function of one bit $z_l (i,j)$.

*Lemma 8.* Let $d >= 1$, $h = d+1$, and let a circuit with $W$ input wires, all $d$-local, be given together with such a description, in which all places are live. There are an offset $r$, a set of dead places and a set $R$ of input wires such that, when the buffer bits at dead places are set to $0$, conditions (1) and (2) of Theorem 5 hold, $rho abs(R) <= d W$ and $n_"dead" <= d abs(R)$.

*Proof.* Each wire reads at most $d$ positions, so there are at most $d W$ pairs of a wire and a row position read by it. Choose the slot $r$ for which the number of such pairs is smallest, and let $R$ be the set of wires that read a row position of slot $r$; then $rho abs(R) <= d W$. Call a place $(i,j)$ dead if a wire of $R$ reads a buffer position holding a bit $z_l (i,j)$; there are at most $d abs(R)$ dead places. After the dead buffer bits are set to $0$, a wire of $R$ reads only constants and functions of $x$. A wire outside $R$ reads no row position of slot $r$, so it reads constants and at most $d$ buffer positions, which belong to at most $d$ of the $d+1$ parties. $square$

Setting buffer bits at dead places to $0$ replaces the label by the label of Theorem 5 with these dead places. This is why the theorem allows a mask: no index of the label has to be given up, and the placement of the buffers does not depend on the circuit.

= Words over $A_5$

Let $C$ be the set of the $24$ five-cycles in $A_5$. It is closed under inverses and under conjugation, also by odd permutations, and it generates $A_5$. We write permutations of ${0,dots,4}$ as lists of images and compose them as functions, $(p q)(i) = p(q(i))$. The following identities are checked by direct computation.

- With $a = (1,2,3,4,0)$, $b = (1,2,4,0,3)$ and $e = b a b^(-1)$ we have $e a e^(-1) a^(-1) = (1,3,0,4,2) =: c$, and $a, b, c in C$.
- $c = v w$ for the involutions $v = (1,0,3,2,4)$ and $w = (0,2,1,4,3)$.
- $v = c_1 c_2$ and $w = c_3 c_4$ with $c_1 = (2,3,1,4,0)$, $c_2 = (2,4,1,0,3)$, $c_3 = (1,3,4,2,0)$, $c_4 = (4,3,0,2,1)$, all in $C$.

All five-cycles are conjugate in $S_5$, and conjugation by an element of $S_5$ is an automorphism of $A_5$ preserving $C$. So every $u in C$ can be written as $u = e a e^(-1) a^(-1)$ with $a in C$ and $e = b a b^(-1)$, $b in C$, and as $u = v w$ with involutions $v, w$ that are each a product of two elements of $C$.

A _controlled letter_ $u^t$, for $u in A_5$ and a bit $t$, is $u$ if $t = 1$ and the identity otherwise.

*Lemma 9 (conjunction words).* For every $u in C$ and $j >= 0$ there is a sequence of $N_j 2^j$ controlled letters $c_1^(t_(i_1)), c_2^(t_(i_2)), dots$ with labels in $C$ and bits among $t_1, dots, t_(N_j)$, whose product is $u$ if all the bits are $1$ and the identity otherwise.

*Proof.* For $j = 0$ take $u^(t_1)$. For $j = 1$ write $u = e a e^(-1) a^(-1)$ and take $e^(t_1) a^(t_2) (e^(-1))^(t_1) (a^(-1))^(t_2)$. For $j + 2$ write $u = e a e^(-1) a^(-1)$ with $e = b a b^(-1)$. Let $X$ and $Z$ be words of height $j+1$ for $a$ on disjoint sets of bits and $Y$ a word of height $j$ for $b$ on further bits. The inverse of a word is the reversed word with inverted labels. Take
$ Y X Y^(-1) Z Y X^(-1) Y^(-1) Z^(-1). $
If all bits are $1$ its value is $e a e^(-1) a^(-1) = u$. If $X$ or $Z$ evaluates to the identity, the rest cancels. If $Y$ does, the value is $X Z X^(-1) Z^(-1)$ with $X, Z in {1, a}$, which is the identity. The word has $N_(j+2) = 2 N_(j+1) + N_j$ bits and length $4 N_(j+1) 2^(j+1) + 4 N_j 2^j = N_(j+2) 2^(j+2)$. $square$

We use that $2^j <= N_j <= 3^j$, that $N_(j+1) <= 3 N_j$, and that $(1 + sqrt(2))^j <= (1+sqrt(2)) N_j$, which follows by induction from the recursion. With $gamma = log_(1+sqrt(2)) 2$ the last inequality gives $4^j <= 4 N_j^(2 gamma)$. The length of the conjunction word is thus at most $2 N_j^(1+gamma)$ with $1 + gamma = 1.786...$; for comparison, Cai and Lipton \[8, Theorem 4.2\] simulate every balanced formula of size $s$ by a width-five permutation branching program of length $O(s^(1.811))$. The exponent $alpha = 1 + 2 gamma$ of Theorems 1 and 2 comes from this length.

*Proof of Theorem 2.* Let $ell = ceil(log_2 m)$, $h = d+1$, $Q = 2 N_d 2^d$, $B = 4^d (ell(d+1) + d)$ and $ell' = B d Q$. Suppose a circuit with $W$ wires computes $f(w_1 dots.c w_n)$, and let its output be $beta xor [r_"top" != a]$.

_The word._ The set of $g$ with $f(g) = f(1)$ is not all of $A_5$, and $C$ is a generating set closed under inverses, so there are $g in A_5$ and $c in C$ with $f(g) != f(g c)$; replacing $(g, c)$ by $(g c, c^(-1))$ if necessary, $f(g) = beta$ and $f(g c) != beta$. Let $H$ be least with $2^(N_H) >= n^32$; then $2^(N_H) < n^96$. Put $k = N_H$ and $P = k 2^H$, and take the conjunction word of height $H$ for $c$ on bits $t_1, dots, t_k$. It has $P$ controlled letters. We substitute $t_i = [x_i = lambda(z)_i]$, with $q$ places per index and all places live, and replace each controlled letter $u^(t_i)$ as follows. Write $u = v w$ with involutions $v$ and $w$. As $v^2 = 1$,
$ v^([x_i = lambda(z)_i]) = v dot v^(x_i) dot product_(j < q) v^(product_l z_l (i,j)), $
and similarly for $w$. The factor $v$ is a constant position. The factor $v^(x_i)$ is spread over $rho$ row positions, one per slot; for the offset $r$, the position of slot $r$ holds $v^(x_i)$ and the others hold the identity. Each factor $v^(product_l z_l (i,j))$ is a block of $Q$ buffer positions: write $v = c_1 c_2$ with $c_1, c_2 in C$ and concatenate the conjunction words of height $d$ for $c_1$ and for $c_2$, in which the $N_d >= d + 1$ bits are replaced by the bits $z_1 (i,j), dots, z_h (i,j)$ so that every party occurs. The block evaluates to $v$ if all $z_l (i,j)$ are $1$ and to the identity otherwise. The whole word consists of $g$ followed by $P$ groups of $2(1 + rho + q Q)$ positions, padded with identities to length $n$. Its product is $g c$ if $x = lambda(z)$ and $g$ otherwise. Hence the top residue differs from $a$ exactly when $x = lambda(z)$.

_Parameters._ Let $q' = floor((n - 1 - 2P) \/ (32 P))$, $rho = 8 q'$ and $q = floor(8 q' \/ Q)$. Then $n <= 64 P q'$, and the word fits since $2(1 + rho + q Q) <= 2 + 32 q'$. We have $P <= k^2$ and $k < 96 log_2 n$. For $n >= n_0 (m)$ we have $m <= n$ and $4 k^4 <= n$. Together with $(32 (4^d Q + 8) + 2)^2 <= 2^17 dot 576^d <= n$ this yields $(32 (4^d Q + 8) + 2) k^2 + 2 <= n$ and hence $q' >= 4^d Q + 8$. It follows that $4 q' <= q Q$ and $q >= 8 dot 4^d$.

_The engine applies if $W$ is small._ Assume $ell' W <= q'^2 k$. Let $r$, $R$ and the dead places be as in Lemma 8, and $L = abs(R)$, so $8 q' L <= d W$ and $n_"dead" <= d L$. Then $B d W Q <= q'^2 k <= q' dot q Q dot k$, so $8 B L q' <= B d W <= q' q k$ and $8 B L <= q k$. Also $8 dot 4^d k <= q k$. With $T = 2^d$,
$ T(T-1)(ell h L + k) + d L <= B L + 4^d k <= (q k) / 4 <= (floor(k\/4) + 1) q. $
Theorem 5 with $a_0 = floor(k\/4)$ gives $2^k <= (beta_k + 1) X$, where $beta_k = sum_(i <= k\/4) binom(k,i)$ and $X = ell (m M + 2)$.

_Contradiction._ From $4^k = sum_(S subset.eq [k]) 3^(k - abs(S))$ we get $3^k beta_k <= 3^(floor(k\/4)) 4^k$. Then $6^k <= 2 X dot 3^k beta_k <= 2X dot 3^(k\/4) 4^k$, so $(27\/16)^k <= (2X)^4$ and $8^k <= (2X)^16$. As $2^k >= n^32$, this gives $2 X >= n^6$. But $ell M <= ell' W <= q'^2 k <= n^3$ and $ell <= m <= n$, so $X <= n^4 + 2n < n^6 \/ 2$.

_Conclusion._ Therefore $q'^2 k < ell' W$. With $n <= 64 k 2^H q'$ we get $n^2 <= 4096 k^2 4^H q'^2 < 4096 dot k 4^H dot ell' W$, and $k 4^H <= 4 k^(1 + 2 gamma) = 4 k^alpha < 4 (96 log_2 n)^alpha$. $square$

*Proof of Theorem 1.* This is the case $d = 1$ of Theorem 2, with $c^(-1) = 16384 dot 96^alpha dot ell'(m,1)$. The constant stated in Theorem 1 is obtained by a variant for two parties: write $v = a' b' a'^(-1) b'^(-1)$ and use the block $a'^(s) b'^(t) a'^(-s) b'^(-t)$ of four letters for the bits $s = z_1 (i,j)$ and $t = z_2 (i,j)$; fix the residues of the touched bottom gates separately for the two buffers, which gives a rectangle instead of a cylinder intersection; and use Lemma 6 for $h = 2$. A similar computation, with $ell$ in place of $ell'$, gives the stated constant. $square$

*Proof of Corollary 3.* Let a circuit compute $f(w_1 dots.c w_n)$ on $G^n$ and let $n >= 1$. Substituting $w_1 = t phi(y_1)$ and $w_i = phi(y_i)$ for $i >= 2$ gives a circuit of the same size on $A_5^n$ whose input wires are still $d$-local and which computes $f(t phi(y_1 dots.c y_n))$. Apply Theorem 2 for the fixed $d$. $square$

= A function that is easier with four layers

*Proof of Theorem 4(a).* Let $h = d+1$, $ell = ceil(log_2 m)$, $B = 4^d (ell(d+1)+d)$ and $ell' = 256 B d$. Let a circuit with $W$ wires and output $beta xor [r_"top" != a]$ compute $F_N^((h))$. Restrict the input as follows: $s = beta$; $x_(i j) = x_i$ if $j = r$ and $x_(i j) = 0$ otherwise, for an offset $r < b$; and $u_(l i j) = z_l (i,j)$. Then $xor.big_j x_(i j) = x_i$, and the output is $beta xor [x = lambda(z)]$ with $q = b$ places per index. The positions $x_(i j)$ are row positions of slot $j$, so $rho = b$. Take $r$, $R$ and the dead places from Lemma 8 and $L = abs(R)$, so $b L <= d W$.

For large $N$ we have $b >= 256 dot 4^d$, $N <= 2(d+2) k b$ and $N >= (6m)^11$. Assume $ell' W <= b^2 k$. Then $256 B L b <= 256 B d W <= b^2 k$, so $256 B L <= b k$, and $256 dot 4^d k <= b k$. With $T = 2^d$,
$ T(T-1)(ell h L + k) + d L <= B L + 4^d k <= (b k) / 128 <= (floor(k\/128)+1) b. $
Theorem 5 with $a_0 = floor(k\/128)$ gives $2^k <= (beta_k + 1) X$ with $beta_k = sum_(i <= k\/128) binom(k,i)$ and $X = ell(m M + 2)$. From $128^k = sum_S 127^(k - abs(S))$ we get $127^k beta_k <= 127^(floor(k\/128)) 128^k$, hence $254^k <= 2X dot 127^(k\/128) 128^k$ and, raising to the power $128$, $127^(127 k) 2^(128 k) <= (2X)^128 2^(896 k)$. As $127^127 >= 2^887$, this gives $2^(119 k) <= (2X)^128$. Since $4 k >= 9 ceil(log_2 N)$ we get $N^1071 <= 2^(476 k) <= (2 X)^512$. But $ell M <= ell' W <= b^2 k <= N^2$, so $2X <= 6 m N^2$ and $N^47 <= (6m)^512$, contradicting $N >= (6m)^11$.

Therefore $b^2 k < ell' W$. With $N <= 2(d+2) k b$ and $k <= 12 log_2 N$ we get $N^2 <= 4 (d+2)^2 k dot k b^2 < 48 (d+2)^2 ell' log_2 N dot W$. $square$

The count of labels is used here with a small threshold $k\/128$, because $2^k$ must exceed $N^2$ by a polynomial factor while $k$ stays below $(log_2 N) \/ log_2 3^(1\/4)$, which is what the next construction needs.

*Proof of Theorem 4(b).* Write $u_(i j) = u_(0 i j)$ and $v_(i j) = u_(1 i j)$, and $k = 4 g$. All gates output $1$ exactly when the number of ones on their incoming wires is not divisible by $6$. The index $i < k$ is a pair of a _group_ $i' < g$ and one of four members.

_Layer 1._ A gate $rho_i$ for each $i$ with $3$ wires from each $x_(i j)$: it outputs $xor.big_j x_(i j)$. For each $(i,j)$ three gates with inputs $u_(i j)$, with $v_(i j)$, and with both; they output $u_(i j)$, $v_(i j)$ and $u_(i j) or v_(i j)$, and the sum of the three outputs is $u_(i j) v_(i j)$ modulo $2$. A gate with one wire from $s$. This layer has $7 k b + 1$ wires. Let $e_i$ be the parity of the outputs of the $1 + 3b$ gates $rho_i$, $(i,j,dot)$; then $e_i = 1$ exactly when block $i$ violates its equation.

_Layer 2._ For every group $i'$ and every nonempty set $U$ of its four members, a gate with $3$ wires from each of the $1 + 3b$ layer-1 gates of each $i in U$. It outputs $xor.big_(i in U) e_i$. Since $sum_U abs(U) = 32$, these are $24 k (1 + 3b)$ wires. A gate copying $s$. If some member of group $i'$ has $e_i = 1$ then exactly $8$ of the $15$ gates of the group output $1$, otherwise none. Let $y_(i') in {0,1}$ indicate the first case.

_Layer 3._ Let $Lambda_g$ be the set of nonzero vectors $mu in {0,1,2}^g$ whose first nonzero coordinate is $1$, so $abs(Lambda_g) = (3^g - 1)\/2$. For every $mu in Lambda_g$ a gate that receives from each layer-2 gate of group $i'$ four wires if $mu_(i') = 1$, two wires if $mu_(i') = 2$ and none if $mu_(i') = 0$. The number of ones it receives is $sum_(i') 8 y_(i') dot (4 "or" 2) equiv 2 sum_(i') mu_(i') y_(i') (mod 6)$, so it outputs $[mu dot y equiv.not 0 (mod 3)]$. A gate copying $s$. This layer has at most $60 g (3^g-1) \/ 2 + 1$ wires.

_Layer 4._ The output gate receives $3$ wires from every gate $mu$, $3$ from the copy of $s$ and $3$ from the constant $1$. It outputs the parity of $s + 1 + abs({mu in Lambda_g : mu dot y equiv.not 0})$. The nonzero vectors of $bb(F)_3^g$ come in pairs $plus.minus mu$ and $Lambda_g$ contains one of each pair; if $y != 0$ then $2 dot 3^(g-1)$ vectors have $mu dot y != 0$, so the count over $Lambda_g$ is $3^(g-1)$, which is odd; if $y = 0$ it is $0$. Hence the output is $s xor [y = 0] = F_N^((2))$.

_Count._ The total is at most $79 k b + 24 k + 63 (g+1) 3^g + 9$. Here $3 k b <= N - 1$, and $3^g = N^(log_2 3 dot 9\/16 + o(1)) = o(N \/ log N)$ because $g <= (9 ceil(log_2 N) + 15) \/ 16$ and $3^9 < 2^15$. $square$

*Proposition 10.* $F_N^((2))$ has a strictly layered circuit of three layers of the same gates with $O(N^(13\/4))$ wires.

*Proof.* Keep layer 1. In layer 2 take, for every nonempty $U subset.eq [k]$, a gate with $3$ wires from each of the $1 + 3b$ gates of each $i in U$; it outputs $xor.big_(i in U) e_i$, and $2^(k-1)$ of these gates output $1$ if some $e_i = 1$ and none otherwise. Choose $c' in {1, dots, 5}$ with $c' 2^(k-1) equiv 4 (mod 6)$. The output gate receives $c'$ wires from each of these gates, $4$ wires from a copy of $s$ and $2$ from the constant $1$. Its sum is $4 [e != 0] + 4 s + 2$ modulo $6$, which is nonzero exactly when $[e != 0] = s$, that is, when $s xor [e = 0] = 1$. The second layer has $3 (1+3b) k 2^(k-1) + 1 = O(N 2^k)$ wires and $2^k <= 16 (2N)^(9\/4)$. $square$

So the depth-three wire complexity of $F_N^((2))$ lies between $c N^2 \/ log N$ and $O(N^(13\/4))$.

= Constant-depth preprocessing below the modular layers

We now let the modular layers read, in addition to single letters, the outputs of a circuit of AND and OR gates. A _source_ is either a letter of the word $w in A_5^n$ or a gate of a directed acyclic circuit with $S$ gates of unbounded fan-in AND and OR and depth at most $D$, whose inputs are arbitrary predicates of single letters. Every input wire of the modular part reads one source and carries an arbitrary function of it into $ZZ_m$. Only the wires of the modular part are counted, including its input wires; the AND and OR gates are free. Modular gates do not feed AND or OR gates.

Let $sigma = 60$. A _letter tree_ is a decision tree whose nodes query one letter and branch $sigma$ ways. An _equality term_ of width $u$ is a conjunction of at most $u$ conditions $w_p = g$ on distinct positions. A _random restriction with $k$ survivors_ of a set of $L$ live positions keeps a uniformly random set of $k$ positions live and assigns independent uniform letters to the others.

*Lemma 11 (switching whole letters).* Let $F$ be a disjunction of equality terms of width at most $u$ on $L$ positions, and let $A >= 2$ and $k <= L \/ (8 sigma^2 u A)$. Under a random restriction with $k$ survivors, the probability that $F$ is not computed by a letter tree of depth less than $s$ is at most $A^(-s)$, for every $s >= 1$.

*Proof.* This is Razborov's proof \[10\] of the switching lemma of Håstad \[9\], with letters in place of bits. Order the terms. The canonical tree of $F$ under a restriction $pi$ looks for the first term not falsified by the letters known so far. If there is none it outputs $0$. If that term is satisfied it outputs $1$. Otherwise it queries all live positions of that term, in order, and continues. It computes $F$ restricted by $pi$.

Suppose the canonical tree has a path with at least $s$ queries. Take the first such path and cut it at the end of the batch of queries containing the $s$-th query. Let $j$ be the number of queries, so $s <= j <= s + u - 1$, let $t_1, t_2, dots$ be the terms of the batches, and let $pi'$ be $pi$ with the live positions of each $t_i$ set to the values that $t_i$ demands. Then $pi'$ has $k - j$ live positions. We claim that $pi$ can be recovered from $pi'$ and from a string giving, for each of the $j$ queries, the index of its position inside its term, the letter answered on the path, and one bit saying whether the batch ends. Indeed, $t_1$ is the first term not falsified by $pi'$: earlier terms are falsified by $pi$, and $t_1$ is satisfied by $pi'$. The string tells which positions of $t_1$ were queried and how they were answered on the path. Replace the letters of $pi'$ at these positions by the answers. Now $t_2$ is the first term not falsified, for the same reason, and so on. At the end all $j$ positions are known and can be made live again.

The number of restrictions with $k - j$ live positions is $sigma^j binom(L, k-j) \/ binom(L, k) <= (sigma k \/ (L - k))^j$ times the number with $k$ live positions, and there are $(2 u sigma)^j$ strings. So the probability is at most $sum_(j >= s) (2 u sigma^2 k \/ (L-k))^j <= sum_(j >= s) (2A)^(-j) <= A^(-s)$, using $k \/ (L-k) <= 2 k \/ L$. $square$

A function computed by a letter tree of depth less than $u$ is a disjunction of the equality terms of its accepting paths, of width less than $u$, and so is its negation.

*Theorem 12.* Let $m >= 2$, $D >= 1$, $S >= 1$ and $t >= 1$. Put $omega = ceil(log_2 (4S))$, $A = ceil((2S)^(1\/t))$ and
$ n' = floor(n / ((16 sigma^2 omega)^(D-1) dot 8 sigma^2 omega A)). $
If $n' >= n_0 (m)$ and $2^17 dot 576^t <= n'$, then every circuit as above whose modular part has depth at most three over $ZZ_m$ and which computes a nonconstant function of the product of $w in A_5^n$ has at least
$ n'^2 / (16384 dot 96^alpha dot 12 ceil(log_2 m) t^2 1440^t dot (log_2 n')^alpha) $
wires in its modular part. In particular, for $S <= n^(O(1))$ and $D = o(log n \/ log log n)$ the choice $t = ceil(sqrt(log_2 n))$ gives $n^2 \/ (2^(O(sqrt(log n))) (O(log n))^(2D)) = n^(2-o(1))$ wires.

*Proof.* Assign levels to the AND and OR gates so that a gate of level $i$ has children of smaller levels or letter predicates. We restrict in $D$ rounds and keep the invariant that after round $i < D$ every gate of level at most $i$ is computed by a letter tree of depth less than $omega$ on the live positions. In round $i < D$, a gate of level $i$ is an OR of functions with letter trees of depth less than $omega$, or of letter predicates, hence a disjunction of equality terms of width at most $omega$; an AND gate is the negation of such a disjunction. Lemma 11 with $A = 2$, $u = omega$, $s = omega$ and $floor(L \/ (16 sigma^2 omega))$ survivors shows that each such gate fails to get a tree of depth less than $omega$ with probability at most $2^(-omega) <= 1\/(4S)$. Fix a restriction for which no gate of level $i$ fails. Trees of gates of lower levels only shrink. In round $D$ apply Lemma 11 to all $S$ gates with $u = omega$, the given $A$, $s = t$ and $floor(L\/(8 sigma^2 omega A))$ survivors; each gate fails to get a tree of depth less than $t$ with probability at most $A^(-t) <= 1\/(2S)$. Fix a restriction for which none fails. Now $n'$ positions are live.

The word is now $b_0 y_1 b_1 dots.c y_(n') b_(n')$ with fixed $b_i in A_5$ and free letters $y_i$. Replacing $y_1$ by $b_0^(-1) y_1$, then $y_i$ by $b_(i-1)^(-1) y_i$, and finally absorbing $b_(n')$ into the last letter, are bijections of single letters, after which the product is $y_1 dots.c y_(n')$.

A wire of the modular part reading a gate $G$ carries $psi(G)$ for some $psi : {0,1} -> ZZ_m$, which equals $psi(0) + sum_pi (psi(1) - psi(0)) [pi]$, the sum over the accepting paths $pi$ of the tree of $G$. Each $[pi]$ depends on fewer than $t$ letters, and there are at most $sigma^t$ paths. Replace the wire by one wire per path and one constant wire. A wire reading a letter is $1$-local or constant after the restriction. The result is a circuit of depth at most three with $t$-local input wires and at most $(sigma^t + 1) W$ wires that computes a nonconstant function of $y_1 dots.c y_(n')$. Theorem 2 with $d = t$ and $ell'(m,t) (sigma^t + 1) <= 12 ceil(log_2 m) t^2 1440^t$ gives the bound. $square$

= Other groups

The proofs of Theorems 1 and 2 use of $A_5$ only the set $C$ of Section 3. Call a subset $C$ of a group $G$ a _label class_ if it is closed under inverses and under conjugation by all of $G$, generates $G$, and every $u in C$ can be written

- as $u = e a e^(-1) a^(-1)$ with $e = b a b^(-1)$ and $a, b in C$, and
- as $u = v w$ with $v^2 = w^2 = 1$, where each of $v$ and $w$ is a commutator of two elements of $G$ and a product of two elements of $C$.

By Section 3 the five-cycles are a label class of $A_5$; the involutions $v$ and $w$ there are commutators, like every element of $A_5$. A subgroup is _perfect_ if it is generated by the commutators of its elements. Fix $m >= 2$ and $d >= 1$. We say that a group $G$ _has the bound_ if there are $c > 0$ and $n_0$ such that for all $n >= n_0$ and every $f : G -> {0,1}$ that is not constant on some coset $t R$ of some perfect normal subgroup $R$ of $G$, every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 dots.c w_n)$ for all $w in G^n$ has at least $c n^2 \/ (log_2 n)^alpha$ wires.

A finite group $G$ has a largest perfect normal subgroup, the last term $G^((infinity))$ of its derived series, and the condition on $f$ is then that $f$ is not constant on some coset of $G^((infinity))$. If $f$ is constant on all these cosets, then $f(w_1 dots.c w_n)$ is a property of the product of a word over the solvable group $G \/ G^((infinity))$, and such properties have circuits of modular gates of constant depth and polynomial size for a suitable modulus \[12\]. A solvable group has the bound vacuously, and the bound is invariant under isomorphism.

*Theorem 13.* Let $m >= 2$ and $d >= 1$.

(a) Every group with a label class has the bound. For such a group the wire bound holds for every nonconstant $f$.

(b) Let $H$ have the bound. There are $c > 0$ and $n_0$ such that for every group $G$, homomorphism $phi : H -> G$, $t in G$ and $f : G -> {0,1}$ for which $h |-> f(t phi(h))$ is not constant on some coset of a perfect normal subgroup of $H$: every circuit as above that computes $f(w_1 dots.c w_n)$ on $G^n$, $n >= n_0$, has at least $c n^2 \/ (log_2 n)^alpha$ wires.

(c) Let $H$ be perfect and have the bound, and let $phi : H -> G$ be a homomorphism such that every perfect normal subgroup of $G$ lies in the normal closure of $phi(H)$. Then $G$ has the bound.

(d) Let $pi : G -> Q$ be a surjective homomorphism with solvable kernel. If $Q$ has the bound, so does $G$.

(e) Let $G$ be finite and $N$ a normal subgroup. If $N$ and $G \/ N$ have the bound, so does $G$. In particular the direct product of two finite groups with the bound has the bound.

*Proof.* (a) The proof of Theorem 2 in Section 3 uses only the two displayed properties of $C$, Lemma 9, and a choice of $g in G$ and $c in C$ with $f(g) != f(g c)$, which exists for nonconstant $f$ because $C$ generates $G$.

(b) Substitute $w_1 = t phi(y_1)$ and $w_i = phi(y_i)$ for $i >= 2$, as in the proof of Corollary 3.

(c) Let $f$ be nonconstant on $t R$. The set of $h in G$ with $f(y h) = f(y)$ for all $y in G$ is a subgroup. It does not contain $R$, so it does not contain the normal closure of $phi(H)$, and there are $y, g in G$ and $k in H$ with $f(y g phi(k) g^(-1)) != f(y)$. Apply (b) to the homomorphism $h |-> g phi(h) g^(-1)$ and the translate $y$; the perfect normal subgroup of $H$ is $H$ itself.

(d) Let $K$ be the kernel and $K = K_0 >= K_1 >= dots >= K_l = 1$ its derived series. Each $K_i$ is normal in $G$, and $G \/ K_(i+1) -> G \/ K_i$ has the abelian kernel $K_i \/ K_(i+1)$. So it suffices to treat an abelian kernel $A$. Write $[x,y] = x y x^(-1) y^(-1)$. Let $f$ be nonconstant on $t R$ with $R$ perfect and normal. We find $z in R$ and $x in G$ such that $f(t z [x, l])$ depends only on $pi(l)$, for $l in G$, and such that the function $g$ on $Q$ given by $g(pi(l)) = f(t z [x,l])$ takes two different values on $pi(R)$.

_First case:_ $f(t z [a, r]) != f(t z)$ for some $z, r in R$ and $a in A$. Take $x = a$. For $a' in A$ we have $[a, l a'] = [a, l]$ because $A$ is abelian and normal, so $g$ is well defined; $g(1) = f(t z)$ and $g(pi(r)) = f(t z [a,r])$.

_Second case:_ $f(t z [a,r]) = f(t z)$ for all $z, r in R$ and $a in A$. Since $R$ is generated by commutators of its elements and $f$ is not constant on $t R$, there are $z, x, b in R$ with $f(t z [x,b]) != f(t z)$. For $l in G$ and $a in A$,
$ [x, l a] = [x, l] dot l [x, a] l^(-1) = [x,l] dot [a', x']^(-1), quad x' = l x l^(-1) in R, quad a' = l a l^(-1) in A, $
and both $z [x,l]$ and $z' = z [x,l] [a',x']^(-1)$ lie in $R$. The assumption of this case for $z'$, $a'$ and $x'$ gives $f(t z [x, l a]) = f(t z [x,l])$. So $g$ is well defined, $g(1) = f(t z)$ and $g(pi(b)) = f(t z [x,b])$.

The subgroup $pi(R)$ is perfect and normal in $Q$. Choose a lift $sigma(q) in G$ of every $q in Q$. Given a circuit for $f$ on words of length $n$, let $k = floor((n-2)\/2)$ and substitute, for $q in Q^k$, the word
$ t z x, quad sigma(q_1), dots, sigma(q_k), quad x^(-1), quad sigma(q_k)^(-1), dots, sigma(q_1)^(-1), $
followed by the identity if $n$ is odd. Its product is $t z [x, L]$ with $L = sigma(q_1) dots.c sigma(q_k)$ and $pi(L) = q_1 dots.c q_k$. Every letter of this word is a constant or a function of one $q_i$, so the circuit obtained has the same number of wires, its input wires are still $d$-local, and it computes $g(q_1 dots.c q_k)$. Since $n \/ 4 <= k <= n$ for $n >= 8$, the bound for $Q$ at length $k$ gives the bound for $G$ with $c \/ 16$ in place of $c$.

(e) Let $P$ be the last term of the derived series of $N$. It is perfect and normal in $G$, and $N \/ P$ is solvable. Let $f$ be nonconstant on $t R$. If $f(y p) != f(y)$ for some $y in G$ and $p in P$, apply (b) to the inclusion of $N$ in $G$ and the translate $y$. Otherwise $f$ is a function on $G \/ P$, and there it is not constant on a coset of the image of $R$. The group $G \/ P$ maps onto $G \/ N$ with the solvable kernel $N \/ P$, so it has the bound by (d). Substituting lifts of the letters of a word over $G \/ P$ turns a circuit for $f$ into one for this function with the same number of wires. For a product $G times H$ take $N = G times 1$. $square$

Part (d) covers groups such as $"SL"(2,5)$, which has no label class, since its only involution is central, but maps onto $A_5$ with a kernel of order two.

*Corollary 14.* Let $m >= 2$, $d >= 1$ and $r >= 5$. There are $c > 0$ and $n_0$ such that for $n >= n_0$ every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 dots.c w_n)$ has at least $c n^2 \/ (log_2 n)^alpha$ wires, in each of the following two cases: $f$ is a nonconstant function on the alternating group $A_r$ and $w in A_r^n$; or $f$ is a function on the symmetric group $S_r$ that is not constant on at least one of the two cosets of $A_r$, and $w in S_r^n$.

*Proof.* The group $A_5$ is perfect and embeds in $A_r$. The normal closure of its image is $A_r$ because $A_r$ is simple, and every perfect subgroup of $S_r$ lies in $A_r$. Apply Theorem 13(a) and (c). $square$

A function on $S_r$ that is constant on both cosets of $A_r$ is a function of the sign, and the sign of a product is a parity of $n$ bits.

*Theorem 15.* Let $G$ be a finite group all of whose nonabelian composition factors have the bound. Then $G$ has the bound.

*Proof.* By induction on the order of $G$. Let $N$ be a minimal normal subgroup. If $N$ is abelian, it has the bound vacuously. Otherwise $N$ is isomorphic to a direct power $S^k$ of a nonabelian composition factor $S$ of $G$, and has the bound by Theorem 13(e). The composition factors of $G \/ N$ are composition factors of $G$, so $G \/ N$ has the bound by induction, and Theorem 13(e) applies to $N$ and $G \/ N$. $square$

*Proposition 16.* (a) Each of the following simple groups has a label class: the twenty nonabelian simple groups of order at most $20160$, namely $A_5$, $A_6$, $A_7$, $A_8$, $"PSL"(2,q)$ for $q = 7, 8, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31$, $"PSL"(3,3)$, $"PSL"(3,4)$, $"PSU"(3,3)$ and $M_(11)$; and also $"PSL"(2,q)$ for $q = 32, 37, 41, 43, 47$ and the Suzuki group $"Sz"(8)$.

(b) $"PSL"(2,q)$ has a label class for every prime power $q >= 4$.

(c) The Suzuki group $"Sz"(q)$ has a label class for every $q = 2^(2 k + 1) >= 8$.

*Proof.* (a) By exhaustive computation. For each group the largest union of conjugacy classes satisfying the definition was computed in a permutation representation; the program is `groups/label_class_search.py` in the repository. In every case this set consists of nonidentity elements that are products of two involutions.

(b) The groups with $q = 4$ and $q = 5$ are $A_5$, and $q <= 11$ is covered by (a). We use two facts about $"SL"(2,q)$. For $x, y$ with $"tr" x = a$, $"tr" y = b$ and $"tr" x y = c$,
$ "tr" [x,y] = a^2 + b^2 + c^2 - a b c - 2, $
and for every triple $(a, b, c)$ of elements of $bb(F)_q$ there are $x, y in "SL"(2,q)$ with these three traces \[14, Theorem 1\]. Moreover two elements of $"SL"(2,q)$ with the same trace $t != plus.minus 2$ are conjugate. For $a = b = t$ and $c = s$ the commutator has trace $2 t^2 + s^2 - t^2 s - 2$.

_Even $q$._ Let $C$ be the set of all nonidentity elements. The involutions are the nontrivial unipotent elements. They are conjugate, each is the commutator of a diagonal and a unipotent element of a Borel subgroup, and each is a product of two other involutions of the same Sylow $2$-subgroup. Every other element of $C$ lies in a cyclic subgroup with dihedral normalizer, so it is a product of two involutions. Let $u in C$ have trace $tau$. If $tau != 0$, choose $t != 0$ such that $tau \/ t^4$ has absolute trace zero; this is possible because $t |-> t^4$ is a bijection of $bb(F)_q$ and $q >= 4$. Then $s^2 + t^2 s = tau$ has a solution $s$. Take $x, y$ with traces $t, t, s$. They are conjugate, $x = b y b^(-1)$, and $[x,y]$ has trace $tau$, so $b != 1$ and $[x, y]$ is conjugate to $u$. Conjugating $x$, $y$ and $b$ gives $u = [b a b^(-1), a]$ with $a, b in C$. If $tau = 0$, take $a != 1$ diagonal and $b != 1$ upper unitriangular; then $[b a b^(-1), a]$ is a nontrivial unipotent element.

_Odd $q >= 13$._ Let $C$ be the set of images in $"PSL"(2,q)$ of the elements of trace different from $plus.minus 2$. It is closed under inverses and conjugation, and it generates the simple group. An element $x$ of trace different from $plus.minus 2$ has two eigenvalues $lambda != lambda^(-1)$ in $bb(F)_(q^2)$, and it is inverted by some $j in "SL"(2,q)$, which exchanges the two eigenlines. Then $j$ and $j^(-1) x$ have trace zero, so $j^2 = (j^(-1) x)^2 = -1$, and the image of $x$ is the product of the images of $j$ and $j^(-1) x$, which are involutions. The elements of trace zero are conjugate. Each is a commutator, by the two facts for the traces $(0, 1, 1)$, and its image is a product of two other involutions, because the centralizer of an involution in $"PSL"(2,q)$ is a dihedral group of order $q - 1$ or $q + 1$ divisible by $4$. It remains to write a given element of trace $tau != plus.minus 2$ as $[b a b^(-1), a]$. We need $t != plus.minus 2$ and $s$ with $s^2 - t^2 s + 2 t^2 - 2 - tau = 0$. The discriminant $(t^2 - 4)^2 + 4(tau - 2)$ is a square $D^2$ exactly when $(D - t^2 + 4)(D + t^2 - 4) = 4 (tau - 2)$. With $lambda = D - t^2 + 4$ this says
$ t^2 = 4 + 2(tau - 2) \/ lambda - lambda \/ 2, $
so we need $lambda != 0$ with $lambda^2 != 4(tau - 2)$ such that $-lambda^3 \/ 2 + 4 lambda^2 + 2 (tau - 2) lambda$ is a square. This cubic has three distinct roots because $tau != plus.minus 2$, so by the Hasse bound the curve $w^2 = -lambda^3\/2 + 4 lambda^2 + 2(tau-2) lambda$ has at least $q - 2 sqrt(q)$ affine points over $bb(F)_q$. At most five of them have $lambda = 0$ or $lambda^2 = 4(tau - 2)$, and $q - 2 sqrt(q) > 5$ for $q >= 13$. Take $x, y$ with traces $t, t, s$. They are conjugate, $x = b y b^(-1)$, and $b$ may be multiplied on the right by any element of the centralizer of $y$, a cyclic group of order $q - 1$ or $q + 1$ consisting of the elements of determinant $1$ of the algebra $bb(F)_q [y]$. The trace of $b c$ is a linear function of $c in bb(F)_q [y]$, so it takes each of the values $2$ and $-2$ at most twice on this group, and $b$ can be chosen with trace different from $plus.minus 2$. As before $[x, y]$ is conjugate to the given element.

(c) Let $G = "Sz"(q)$, let $F$ be a Sylow $2$-subgroup and $V$ its centre. We use the following facts \[15; 16, Section 2\]. The group $V$ has order $q$ and consists of the identity and the involutions of $F$. The normalizer of $F$ is $F H$ with $H$ cyclic of order $q - 1$, no nonidentity element of $H$ commutes with a nonidentity element of $F$, and the normalizer of $H$ is a dihedral group of order $2(q-1)$. Since $H$ has as many elements as there are involutions in $V$, it permutes them transitively, and by Sylow's theorem all involutions of $G$ are conjugate. Fix $h != 1$ in $H$ and let $C$ consist of the involutions of $G$ and the conjugates of $h$. It is closed under conjugation and under inverses, because the involutions of the normalizer of $H$ outside $H$, which we call reflections, invert $h$; and it generates the simple group $G$.

For two involutions $x, y$ we have $[x, y] = (x y)^2$. Choose $r in H$ with $r^4 = h$, which exists because $H$ has odd order, a reflection $a$, and $b = r a$, again a reflection. Then $b a b^(-1) dot a = (b a)^2$ and $[b a b^(-1), a] = (b a)^4 = r^4 = h$, with $a, b in C$. Next take $a = h$ and an involution $b in V$. For $x in V$ the commutator $[x, a] = x dot a x^(-1) a^(-1)$ lies in $V$, and it is not the identity if $x != 1$. Since $b a b^(-1) = [b,a] a$, we get $[b a b^(-1), a] = [[b,a], a]$, an involution in $V$. Conjugating, every element of $C$ is of the form $[b a b^(-1), a]$ with $a, b in C$, and every involution is a commutator.

An involution $u$ lies in a conjugate $V'$ of $V$, and $u = v dot v u$ for any $v in V'$ other than $1$ and $u$; both factors are involutions, hence commutators, and each of them is in the same way a product of two involutions. Finally $h = h a dot a$ for a reflection $a$, and $h a$ is a reflection. $square$

A _minimal simple group_ is a nonabelian finite simple group all of whose proper subgroups are solvable. By a theorem of Thompson \[13, Corollary 1\], every minimal simple group is $"PSL"(2,q)$ for some $q >= 4$, or $"PSL"(3,3)$, or a Suzuki group $"Sz"(2^p)$ with $p$ an odd prime. Let $S$ be a nonabelian finite simple group and $K$ a subgroup that is minimal among the non-solvable subgroups of $S$. Then $K$ is perfect, and $K$ modulo its largest solvable normal subgroup is a minimal simple group $T$. By Proposition 16 the group $T$ has a label class, so it has the bound; then so does $K$ by Theorem 13(d), and $S$ by Theorem 13(c), because the normal closure of $K$ in $S$ is $S$. With Theorem 15 this gives the following.

*Corollary 17.* Every finite group has the bound, for every $m >= 2$ and $d >= 1$. That is, for every finite group $G$, $m >= 2$ and $d >= 1$ there are $c > 0$ and $n_0$ such that for $n >= n_0$ and every $f : G -> {0,1}$ that is not constant on some coset of $G^((infinity))$, every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 dots.c w_n)$ for all $w in G^n$ has at least $c n^2 \/ (log_2 n)^alpha$ wires.

The argument uses Thompson's theorem but not the classification of the finite simple groups. The constant $c$ it gives depends on $G$: each use of Theorem 13(d) divides it by $16$ for every step of the derived series of a kernel.

= Limits of the method

*Prime powers.* The theorems are stated for all $m >= 2$, but for prime powers they are vacuous for large inputs. This is the classical degree argument; see \[11, Proposition 2.1\] for the usual gates. We include the version for the present model.

*Proposition 18.* Let $m = p^e$ be a prime power and $d >= 1$. There is $n_1 = n_1 (m, d)$ such that for $n >= n_1$ no circuit of depth at most three over $ZZ_m$ with $d$-local input wires computes a nonconstant function of the product of $w in A_5^n$, and for $N >= n_1$ none computes $F_N^((d+1))$.

*Proof.* Consider inputs given by bits $t_1, dots, t_k$ such that every position holds a letter depending on at most one bit. Say that a function of $t$ with values in $ZZ_(p^e)$ has _digit degree_ at most $Delta$ if each of its $e$ base-$p$ digits is a polynomial over $bb(F)_p$ of degree at most $Delta$ in $t$. A $d$-local wire has digit degree at most $d$. If $beta_1, dots, beta_r$ are bits of degree at most $Delta$, then the digit of weight $p^i$ of the integer $sum beta_s$ is $binom(sum beta_s, p^i) mod p$ by Lucas' theorem, which is the elementary symmetric polynomial of degree $p^i$ in the $beta_s$. Every digit $delta in {0, dots, p-1}$ is a sum of $p - 1$ bits $[delta >= c]$, each a polynomial of degree at most $p-1$ in $delta$. Hence the residue of a gate whose incoming wires have digit degree at most $Delta$ is determined by $e^2$ digits of degree at most $p^(e-1)(p-1) Delta$ each, and any function of the residue has digit degree at most $K Delta$ with $K = e^2 (p-1) dot p^(e-1) (p-1)$. Applying this to the bottom gates, the middle gates and the output bit, the output of a circuit of depth at most three is a polynomial over $bb(F)_p$ in $t$ of degree at most $Delta^* = K^3 d$.

For the word problem, take the word $g$ followed by the conjunction word of height $H$ for $c$ of Section 3, with $f(g) != f(g c)$. The output is the AND of $N_H$ bits or its negation, whose unique multilinear representation has degree $N_H$. So $N_H <= Delta^*$, which fails once $n$ exceeds the length of a conjunction word with $N_H > Delta^*$. For the block function put $s = 0$, all $x_(i j) = 0$, $u_(l i j) = 0$ for $j >= 1$, $u_(0 i 0) = t_i$ and $u_(l i 0) = 1$ for $l >= 1$. The function becomes $and.big_i [t_i = 0]$, of degree $k$, and $k$ grows with $N$. $square$

So the content of the theorems lies in moduli with at least two distinct prime factors.

*The output gate.* Theorem 5 needs the top residue to differ from one value exactly on the diagonal. Suppose the output gate accepts a set $A subset.eq ZZ_m$ and that there is a polynomial $p$ over $ZZ_m$ of degree $Delta$ with $p(r) != 0$ exactly for $r in A$, or exactly for $r in.not A$. If $D$ is a sum of $I$ products as in Lemma 7, then the entrywise matrix $p(D)$ is a sum of at most $(I+1)^Delta$ products, and Lemma 7 applies to it. The engine then gives $2^k <= (1 + sum_(i <= a_0) binom(k,i)) dot ell (m M + 3)^Delta$, and taking $2^(N_H)$ to be a larger power of $n$ in Section 3 yields Theorems 1 and 2 with constants depending also on $Delta$. For squarefree $m = p_1 dots.c p_s$ the sets in question are, under the Chinese remainder isomorphism, the boxes $A_1 times dots.c times A_s$ and their complements, with $Delta < max p_i$. This covers an output gate counting modulo a divisor of $m$. It does not cover every set: $A = {0,1}$ in $ZZ_6$ is neither a box nor the complement of one. This extension is formalized for Theorems 1 and 2; see the last section.

*Problem 1.* Prove Theorem 1 for an output gate with an arbitrary accepting set, for example ${0,1} subset.eq ZZ_6$.

*Depth four.* The lower bound for $F_N^((2))$ uses only the restricted inputs of Section 4, and on these inputs the function is still computed by the circuit of Theorem 4(b). So no argument that only inspects a family of this kind can give a superlinear bound at depth four. For the word problem of $A_5$ we know neither a construction with four layers that beats the bound of Theorem 1 nor a nearly quadratic lower bound for four layers.

*Problem 2.* Does the word problem of $A_5$ on $n$ letters require $n^(1+epsilon)$ wires in circuits of four layers of $MOD_6$ gates?

*Larger tables.* Theorem 2 loses the factor $24^d d^2$ and requires $576^d <= n \/ 2^17$. The loss has two sources: a conjunction word over $A_5$ for $d + 1$ parties in every block, and the exponent $2^d$ in Lemma 6.

*Problem 3.* Is there a bound $n^(2-o(1))$ for input wires that read $n^(epsilon)$ letters?

*The exponent.* A conjunction word of length $k^(1+gamma')$ in Lemma 9 would give $alpha = 1 + 2 gamma'$ in Theorems 1 and 2, and the exponent $1 + gamma'$ in Theorem 20 of Section 8. We do not know the least possible $gamma'$. An upper bound $n^(O(1))$ for the word problem of $A_5$ in this model would place $"NC"^1$ in depth three.

*Other groups.* Section 6 leaves two questions. The first concerns the route by which Corollary 17 reaches a simple group, through a minimal simple section of a subgroup.

*Problem 4.* Does every nonabelian finite simple group have a label class? Can the constant $c$ of Corollary 17 be chosen independently of $G$?

The second concerns the other side. A property that is constant on the cosets of $G^((infinity))$ is a property of a word over a solvable group, and Section 6 says nothing about its cost in the present model with three layers and a fixed modulus.

*Problem 5.* Is there a finite solvable group $G$, a modulus $m$ and a property of the product of $n$ elements of $G$ that is computable by circuits of depth three over $ZZ_m$ of polynomial size but requires $n^(1+epsilon)$ wires in such circuits?

= A smaller exponent

In the proof of Theorem 2 the $2^H$ controlled letters that read the same bit $t_i$ share the buffer bits $z_l (i,j)$, so only $k q$ places carry independent buffers, while the row wires are counted over all $P = k 2^H$ letters. This costs a factor $2^H$ on top of the length $P$ of the conjunction word. Giving every letter its own buffers removes this factor. The consistency between letters that read the same bit is then obtained from a set of cells on which the labels take every pattern.

A family $Lambda subset.eq {0,1}^K$ _shatters_ a set $S subset.eq [K]$ if every pattern in ${0,1}^S$ is the restriction to $S$ of an element of $Lambda$.

*Lemma 19 (shattering).* A family $Lambda subset.eq {0,1}^K$ shatters at least $abs(Lambda)$ subsets of $[K]$. Hence, if $abs(Lambda) > sum_(i < s) binom(K, i)$, it shatters a set of $s$ elements.

*Proof.* By induction on $K$. For $K = 0$ a nonempty family shatters $emptyset$. For $K >= 1$ let $Lambda_0$ and $Lambda_1$ be the sets of elements of $Lambda$ with last coordinate $0$, respectively $1$, with that coordinate removed. A set shattered by $Lambda_0 union Lambda_1$ is shattered by $Lambda$, and if $S$ is shattered by $Lambda_0 inter Lambda_1$ then $S union {K}$ is shattered by $Lambda$. Sets of the second kind contain $K$ and those of the first do not, and by induction there are at least $abs(Lambda_0 union Lambda_1) + abs(Lambda_0 inter Lambda_1) = abs(Lambda)$ of them. For the second claim, fewer than $abs(Lambda)$ subsets have fewer than $s$ elements, and every subset of a shattered set is shattered. $square$

The lemma implies the Sauer–Shelah lemma \[17\]. We also use that $sum_(i <= delta K) binom(K,i) <= 2^(H(delta) K)$ for $0 < delta <= 1\/2$, where $H(delta) = -delta log_2 delta - (1 - delta) log_2 (1 - delta)$. This follows from $1 >= sum_(i <= delta K) binom(K,i) delta^i (1-delta)^(K-i)$, because $delta^i (1-delta)^(K-i) >= delta^(delta K) (1-delta)^((1-delta) K) = 2^(-H(delta) K)$ for $i <= delta K$. Numerically $H(1\/4) < 0.812$ and $H(1\/64) < 0.117$.

*Theorem 20.* For every $m >= 2$ and $d >= 1$ there is $n_0$ such that for all $n >= n_0$ the following holds. Let $f : A_5 -> {0,1}$ be nonconstant. Every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 dots.c w_n)$ for all $w in A_5^n$ has at least
$ n^2 / (2^17 dot 9^(1+gamma) dot ell'(m,d) dot (log_2 n)^(1+gamma)), quad 1 + gamma = 1 + log_(1+sqrt(2)) 2 = 1.7864..., $
wires.

So the exponent of the logarithm is the exponent $1 + gamma$ of the length of the conjunction word, instead of $alpha = 1 + 2 gamma$. Unlike Theorem 2, the theorem is stated for a fixed $d$; we have not tracked how $n_0$ depends on $d$.

*Proof.* Let $ell$, $h = d+1$, $T = 2^d$, $Q = 2 N_d 2^d$, $B = 4^d (ell (d+1) + d)$ and $ell' = B d Q$ be as in the proof of Theorem 2. Suppose that a circuit with $W$ wires computes $f(w_1 dots.c w_n)$, let its output be $beta xor [r_"top" != a]$, and choose $g in A_5$ and $c in C$ with $f(g) = beta$ and $f(g c) != beta$ as there. Let $H$ be least with $N_H >= 3 log_2 n$, and put $k = N_H$ and $P = k 2^H$. Then $2^k >= n^3$, $k <= 3 N_(H-1) < 9 log_2 n$, and $2^H = ((1 + sqrt(2))^H)^gamma <= ((1+sqrt(2)) k)^gamma = 2 k^gamma$, so $P <= 2 k^(1+gamma)$. Put $K = 128 P$.

_A switch._ Let $A = (1,0,3,2,4)$, which is the involution $v = c_1 c_2$ of Section 3, and $T_0 = (1,2,0,3,4)$. Then $U = A T_0 A^(-1) T_0^(-1) = (2,3,0,1,4)$ is an involution. The $15$ involutions of $A_5$ form one conjugacy class, so for every involution $v$ there is $l_v in A_5$ with $l_v U l_v^(-1) = v$. If $V$ is a word with product $A^Y$, $Y in {0,1}$, and $V^(-1)$ is the reversed word with inverted letters, then
$ l_v dot V dot T_0 dot V^(-1) dot T_0^(-1) dot l_v^(-1) = v^Y, quad "while" quad V dot V^(-1) = 1. $

_Positions._ For a position $p$ let $"inc"(p)$ be the number of input wires that depend on $p$. Then $sum_p "inc"(p) <= d W$, so at least $n\/2$ positions have $"inc"(p) <= 2 d W \/ n$. We call them _cheap_; every other position holds the identity. The first cheap position holds $g$. The next cheap positions are divided, in order, into $K$ _cells_ of $b = floor((n - 2)\/(2K))$ positions each, and the remaining cheap positions hold the identity. Let $q = floor((b - 6)\/(2Q))$. A cell consists, in this order, of three _paid_ positions, an interval $I$ of $q Q$ positions, one paid position, an interval $I'$ of $q Q$ positions and two paid positions; its remaining positions hold the identity.

_Buffers._ A party is $z_l in {0,1}^([K] times [q])$ for $l <= h$, and a place is a pair $(s,j) in [K] times [q]$. In cell $s$ the interval $I$ is the concatenation of $q$ blocks of $Q$ positions. Block $j$ is the conjunction word of height $d$ for $c_1$ followed by the one for $c_2$, with its $N_d >= h$ bits replaced by $z_1 (s,j), dots, z_h (s,j)$ so that every party occurs, as in the proof of Theorem 2. Its product is $A$ if all $z_l (s,j)$ are $1$ and the identity otherwise. The interval $I'$ holds the inverse of the word in $I$, on the same bits. Every position of $I$ and $I'$ holds a function of one bit of one party.

_Paid positions and dead places._ Let $J$ be the set of the $6 K$ paid positions and $R$ the set of input wires that depend on a position of $J$. As paid positions are cheap, $abs(R) <= 12 K d W \/ n$. A place $(s,j)$ is _dead_ if a wire of $R$ depends on a position of block $j$ of cell $s$, in $I$ or in $I'$; there are at most $n_"dead" <= d abs(R)$ dead places. At dead places the positions of $I$ and $I'$ hold the letters for the bits $0$, so these blocks evaluate to the identity. Then the product of $I$ is $A^(lambda(z)_s)$, where $lambda(z) in {0,1}^K$ is the label of Section 2 with the $K$ cells in the role of the $k$ indices.

_Programming._ A programming $pi$ consists of cells $s_1 < dots < s_(2P)$, involutions $v_1, dots, v_(2P)$ and indices $i_1, dots, i_(2P) in [k]$. For $x in {0,1}^k$ the paid positions of cell $s_sigma$ hold, in order, $v_sigma$, $v_sigma^(x_(i_sigma))$, $l_(v_sigma)$, $T_0$, $T_0^(-1)$ and $l_(v_sigma)^(-1)$, and those of the other cells hold the identity. Let $omega_pi (x, z)$ be the resulting word. By the switch and $v^2 = 1$, cell $s_sigma$ evaluates to $v_sigma^(1 + x_(i_sigma) + lambda(z)_(s_sigma)) = v_sigma^([x_(i_sigma) = lambda(z)_(s_sigma)])$, and every other cell to the identity.

_The fibre._ The set $R$, the gates $B$, the dead places and the set $E$ below are defined from all $6K$ paid positions and from the wires outside $R$, and so do not depend on $pi$. A wire of $R$ depends only on paid positions, on positions holding constants and on positions of dead places, so its value on $omega_pi (x, z)$ does not depend on $z$. A wire $e$ outside $R$ depends on no paid position, so its value depends neither on $x$ nor on $pi$; it depends on at most $d$ positions of intervals, so there is a party $l(e)$ on whose bits it does not depend. These are conditions (1) and (2) of Theorem 5 for every family $omega_pi$, with the $K$ cells as indices. The steps _A popular fibre_ and _Many labels on the fibre_ of the proof of Theorem 5 use only these conditions. They give a set $E$ of tuples of parties, defined by the values of the wires outside $R$ and hence independent of $pi$, with
$ 2^K <= (1 + sum_(i <= a_0) binom(K, i)) abs(lambda(E)) quad "provided" quad T(T-1)(ell h abs(R) + K) + n_"dead" <= (a_0 + 1) q. $
By the step _Splitting the residues_, for $z in E$ and every fixed $pi$ the top residue on $omega_pi (x,z)$ is $tau(x) + sigma(z) + sum_e psi_e (alpha_(v(e)) (x) + beta_(v(e)) (z))$ as displayed there, the functions depending on $pi$.

_A shattered set of cells._ Assume $W <= n q \/ (96 B d)$, and let $n$ be so large that $q >= 8 dot 4^d$. With $a_0 = floor(K\/4)$ the left side of the proviso is at most $B abs(R) + 4^d K <= 12 B K d W \/ n + K q \/ 8 <= K q \/ 4 <= (a_0 + 1) q$. Hence
$ abs(lambda(E)) >= 2^K / (1 + 2^(0.812 K)) >= 2^(0.188 K - 1) > 2^(0.117 K) >= sum_(i < K\/64) binom(K, i), $
using $K >= 128$. By Lemma 19, $lambda(E)$ shatters a set of $K\/64 = 2P$ cells $s_1 < dots < s_(2P)$.

_The diagonal._ Take the conjunction word of height $H$ for $c$ on the bits $t_1, dots, t_k$ given by Lemma 9, with controlled letters $u_1^(t_(j_1)), dots, u_P^(t_(j_P))$, and write $u_rho = v'_rho w'_rho$ with involutions $v'_rho$, $w'_rho$ as in Section 3. Let $pi$ be the programming on the cells $s_1 < dots < s_(2P)$ with $v_(2 rho - 1) = v'_rho$, $v_(2 rho) = w'_rho$ and $i_(2 rho - 1) = i_(2 rho) = j_rho$. For $y in {0,1}^k$ choose $z^y in E$ with $lambda(z^y)_(s_sigma) = y_(i_sigma)$ for all $sigma$. The product of $omega_pi (x, z^y)$ is $g$ times the value of the conjunction word at $t_j = [x_j = y_j]$, that is, $g c$ if $x = y$ and $g$ otherwise. So the top residue on $omega_pi (x, z^y)$ differs from $a$ exactly when $x = y$. As in the step _The diagonal_ of the proof of Theorem 5, the matrix of these residues minus $a$, indexed by $x, y in {0,1}^k$, is a sum of $m M + 2$ products, and Lemma 7 gives $2^k <= ell (m M + 2)$. But $M <= W <= n^2$, so $ell (m M + 2) < n^3 <= 2^k$ for large $n$, a contradiction.

_Conclusion._ Therefore $W > n q \/ (96 B d)$. Since $b >= n\/(2K) - 2$, $q >= (b - 6 - 2Q)\/(2Q)$ and $K = O((log n)^(1+gamma))$, for large $n$ we have $q >= 2 n \/ (9 K Q)$. Then $W > n^2 \/ (432 ell' K) = n^2 \/ (55296 ell' P)$, and $P <= 2 k^(1+gamma) < 2 (9 log_2 n)^(1+gamma)$ gives the claim, since $110592 < 2^17$. $square$

Corollary 3 holds with the bound of Theorem 20, with the same proof. If "has the bound" in Section 6 is read with $1 + gamma$ in place of $alpha$, then Theorem 13(b)–(e) and Theorem 15 hold with the same proofs, and $A_5$ has the bound by Theorem 20; by Theorem 13(c) so does every nonabelian simple group containing a subgroup isomorphic to $A_5$.

*Corollary 21.* Let $m >= 2$ and $d >= 1$, and let $G$ be a finite group each of whose nonabelian composition factors contains a subgroup isomorphic to $A_5$ (for example $A_r$, $S_r$ for $r >= 5$, and groups built from them). There are $c > 0$ and $n_0$ such that for $n >= n_0$ and every $f : G -> {0,1}$ that is not constant on some coset of $G^((infinity))$, every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 dots.c w_n)$ for all $w in G^n$ has at least $c n^2 \/ (log_2 n)^(1+gamma)$ wires. $square$

We have not checked whether the label classes of Proposition 16 admit a switch of the kind used above, so we do not claim the exponent $1 + gamma$ for every finite group.

= Lean formalization

The Lean 4 development, built on Mathlib, checks Theorems 1, 2, 4, 5, 12, 13, 15 and 20, Corollaries 3, 14 and 21, Propositions 10 and 18, Lemmas 6 to 9, 11 and 19, and the extension to other output gates of Section 7. Proposition 16(a) is checked from explicit elements, with the simplicity of $"PSL"(3,3)$ and $"PSL"(3,4)$ as hypotheses. Proposition 16(b), (c) and Corollary 17 are checked relative to results of the literature that enter as explicit hypotheses: the Hasse bound for Proposition 16(b), the structure of the Suzuki groups \[15; 16\] for Proposition 16(c), and these two together with Thompson's classification \[13\] for Corollary 17. The remarks after Theorem 12 and in Section 7 are checked as well. Each of these statements depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; `HeadlineAll.lean` imports the whole development and prints the axioms of each.

The deeper-circuit argument has a separate formalization in the files `Sender*.lean`, for which this paper contains no written proof. `Sender.Output.released_modular` in `SenderOutput.lean` proves the ordinary modular output obstruction from a released table with its final priority cut: an equality table on $2^a$ addresses would encode all subsets in $1+m W$ residues, forcing $2^(2^a) <= m^(1+m W)$ even for composite $m$, and `Sender.Output.eventual_obstruction` proves the reverse strict inequality for fixed modulus, $W <= n^2$ and $n^49 < (a+1)^100$ for sufficiently large $n$. The remaining files construct the chronological transcript and its paid cut from an arbitrary circuit and end in `fixed_depth` (`SenderHeadline.lean`, and for concrete gates `SenderBasis.lean`): for every depth $d$ and modulus $m >= 2$ and all large $n$, an acyclic circuit of depth at most $d$ with $W$ wires whose gates have commutative state monoids of at most $m$ elements, and which computes a nonconstant function of the product of $n$ letters of $A_5$, satisfies $n dot r(n) < c_d W$, where $r$ is a function of the inverse hierarchy $lambda_i$ (`rate_even`, `rate_odd` in `SenderRate.lean`). These files compile without `sorry` and with the three axioms above. Their definitions have not been compared with a written statement, and the theorem is not among the results claimed in this paper.

*Formal statements.* All names are in the namespace `DepthThree`.

#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 5pt,
  [*Statement*], [*Lean theorem*], [*File*],
  [Theorem 1], [`headline`], [`Headline.lean`],
  [Theorem 2], [`headline_local_uniform`], [`Uniform.lean`],
  [Theorem 2 for fixed $d$], [`headline_local`], [`HeadlineLocal.lean`],
  [Corollary 3], [`headline_hom`], [`HeadlineLocal.lean`],
  [Theorem 4(a)], [`block_lower`], [`BlockLower.lean`],
  [Theorem 4(b)], [`upper_bound`, `upper_exact`], [`Upper.lean`],
  [Theorem 4, both parts, one gate convention], [`separation`], [`Separation.lean`],
  [Theorem 5], [`engine`], [`Engine.lean`],
  [Lemma 6 and the count of labels], [`disc_bound`, `cylinder_labels`], [`Cylinder.lean`],
  [Lemma 7], [`diagonal_bound`], [`Rectangle.lean`],
  [Lemma 8 with Theorem 5], [`local_core`], [`Restrict.lean`],
  [Lemma 9 and the facts on $A_5$], [`exists_conj_word`, `goodClass_A5`, `splitTwo_A5`], [`Words.lean`, `WordsLocal.lean`],
  [Lemma 11], [`Switching.switching_lemma`, `Switching.switching_lemma'`], [`Switching/Count.lean`, `Switching/Encode.lean`],
  [Theorem 12], [`Switching.theorem12_ceil` (with $A$ as a parameter: `Switching.theorem12`)], [`Switching.lean`, `Switching/Rounds.lean`],
  [Theorem 13(a)], [`bound_of_goodClass`, `hard_of_goodClass`], [`Groups.lean`],
  [Theorem 13(b)], [`Hard.bound_of_hom`], [`Groups.lean`],
  [Theorem 13(c)], [`Hard.of_normalClosure`], [`Groups.lean`],
  [Theorem 13(d)], [`Hard.of_solvable_kernel`, `Hard.of_abelian_kernel`], [`Groups.lean`],
  [Theorem 13(e)], [`Hard.of_extension`, `Hard.prod`], [`Groups.lean`],
  [Solvable groups, isomorphisms], [`hard_of_isSolvable`, `Hard.of_mulEquiv`], [`Groups.lean`],
  [Corollary 14], [`headline_alternating`, `headline_perm`], [`GroupsPerm.lean`],
  [Theorem 15], [`Hard.of_compositionFactors`, `hard_of_forall_simple`], [`Composition.lean`],
  [Minimal simple section of a simple group (before Corollary 17)], [`exists_minimalSimple_section`, `hard_simple_of_minimalSimple`], [`MinimalSimple.lean`],
  [Proposition 16(b)], [`hasLabelClass_psl2` (cases `hasLabelClass_psl2_even`, `hasLabelClass_psl2_odd`, `hasLabelClass_psl2_small`)], [`Corollary17.lean`, `PSL2/*.lean`, `SmallGroups/*.lean`],
  [Proposition 16(a) for $"PSL"(3,3)$], [`hasLabelClass_psl33`], [`SmallGroups.lean`],
  [Proposition 16(c)], [`hasLabelClass_of_suzukiFacts`], [`Suzuki.lean`],
  [Proposition 16(a)], [`proposition16_a`; `hasLabelClass_A6`, `hasLabelClass_A7`, `hasLabelClass_A8`, `hasLabelClass_psl34`, `hasLabelClass_psl2_of_listedQ`, `hasLabelClass_M11`, `hasLabelClass_PSU33`, `hasLabelClass_Sz8`; `card_M11`, `card_PSU33`, `card_Sz8`, `M11_sharply_four_transitive`], [`Prop16a.lean`, `AltGroups/*.lean`, `PermGroups/*.lean`, `MorePSL2/*.lean`, `PermOrders/*.lean`],
  [Corollary 17], [`corollary17`], [`Corollary17.lean`],
  [Remark after Theorem 12], [`Switching.theorem12_asymptotic`, `Switching.remark12_bound`], [`Remarks/Asymptotic.lean`],
  [Section 7, which sets are covered], [`nonzeroSet_is_box_compl`, `zero_one_mod_six_not_box`, `zero_one_mod_six_no_poly`], [`Remarks/Boxes.lean`],
  [Proposition 10], [`three_layer_bound`, `three_layer_exact`], [`ThreeLayer.lean`],
  [Proposition 18], [`prime_power_word`, `prime_power_block`], [`PrimePower.lean`, `Degree.lean`],
  [Section 7, polynomial of a sum of products], [`poly_products`, `diagonal_bound_poly`], [`OutputGate/Algebra.lean`],
  [Section 7, engine with a polynomial test], [`engineP`], [`OutputGate/Engine.lean`],
  [Section 7, Theorem 2 for other output gates], [`headline_outP_uniform`, `headline_outP`, `headline_outSet`, `headline_outSet_not`], [`OutputGate/Uniform.lean`, `OutputGate/Headline.lean`],
  [Section 7, boxes for squarefree $m$], [`box_poly`, `mod_divisor_poly`, `headline_box`, `headline_mod_divisor`], [`OutputGate/Boxes.lean`],
  [Lemma 19], [`card_le_card_shattered`, `exists_shattered`], [`Shatter.lean`],
  [Theorem 20], [`headline_sharp` (finite core `core_sharp`)], [`Sharp.lean`, `SharpLayout.lean`, `EngineGen.lean`],
  [Corollary 3 with the bound of Theorem 20], [`headline_sharp_hom`], [`Sharp.lean`],
  [Theorem 13(b)–(e) and Theorem 15 with exponent $1 + gamma$], [`HardE.bound_of_hom`, `HardE.of_normalClosure`, `HardE.of_solvable_kernel`, `HardE.of_extension`, `HardE.prod`, `HardE.of_compositionFactors`], [`GroupsSharp.lean`],
  [Corollary 21], [`hardE_sharp_of_factors`; also `hardE_A5_sharp`, `hardE_alternating_sharp`, `hardE_perm_sharp`], [`GroupsSharp.lean`],
)

*Models.* `Model.lean` defines the circuits of Theorem 1 as a structure `Circuit m n G`: numbers of bottom gates, middle gates and wires of the three kinds; for every input wire a source position, a target gate and a function `G → ZMod m`; for every other wire a source, a target and a function `ZMod m → ZMod m`; an offset and a negation bit. `Local.lean` defines `GCircuit m Ω`, in which an input wire carries a function `Ω → ZMod m`, and the predicate `Local d` saying that each of these functions depends on at most `d` positions when `Ω` is a type of words. `Circuit.toG` embeds the first model in the second with `Local 1`, and `headline_of_local` in `Separation.lean` derives the statement of Theorem 1 from `headline_local`, with the constant of Theorem 2. A circuit computes $f$ of the product when `Γ.out w = f (List.ofFn w).prod` for all `w`.

For Theorem 4, `BlockFn.lean` defines `blockFnN h N` on `Fin N → Bool`, which is $F_N^((h))$ with the positions in the order stated in Section 1. `Upper.lean` defines a layer of nonzero $MOD_m$ gates (`ModLayer`: multiplicities of the wires from the previous layer and a number of wires from the constant one) and the four-layer circuits `Circuit4`; `upper_bound` states that for large `N` some `Circuit4 6 (Fin N)` computes `blockFnN 2 N` with at most `27 * N` wires. `Standard.lean` defines three-layer circuits `Circuit3` of the same gates and proves in `Circuit3.exists_toG` that each of them is a `GCircuit` with `Local 1`, the same output and the same number of wires. `separation` states the lower bound for `Circuit3 6 (Fin N)` and the upper bound for `Circuit4 6 (Fin N)` together.

`Groups.lean` defines `Sees f`, saying that `f` is not constant on some left coset of some normal subgroup `R` with `⁅R, R⁆ = R`, and `Hard m d G`, the statement that $G$ has the bound of Section 6 for the modulus `m` and `d`-local input wires. A label class is the conjunction of `GoodClass G C` in `Words.lean` and `SplitTwo G C` in `WordsLocal.lean`; the two formal hypotheses ask for a decomposition $u = v w$ each, one with $v$ and $w$ commutators and one with $v$ and $w$ products of two labels, and the definition in Section 6 asks for both in one decomposition. In `Hard.of_extension` and `Hard.prod` the groups are finite, and `Hard.of_solvable_kernel` has no finiteness assumption. For a finite type `α` with at least five elements, `sees_perm_iff` and `sees_alternating_iff` in `GroupsPerm.lean` identify `Sees` on `Equiv.Perm α` and on `alternatingGroup α` with the conditions of Corollary 14. In `Composition.lean` the hypothesis of `Hard.of_compositionFactors` is that `Hard m d (B ⧸ K)` holds whenever `B` is a subnormal subgroup of $G$ (`Subgroup.IsSubnormal`), `K` a normal subgroup of `B` and `B ⧸ K` a nonabelian simple group. By the Jordan–Hölder theorem these quotients are exactly the composition factors of $G$, since a simple quotient of a subnormal subgroup can be refined into a composition series. `hard_of_forall_simple` concludes `Hard m d G` for every finite group $G$ from `Hard m d S` for every nonabelian finite simple group $S$.

`Sharp.lean` states Theorem 20 as `headline_sharp m hm d hd`: there is `n₀` such that for $n >= n_0$, every nonconstant `f`, and every `Γ : GCircuit m (Fin n → A₅)` with `Γ.Local d` computing `f` of the product, `n^2 / (2^17 * 9^(1 + gamma) * localConst m d * (logb 2 n)^(1 + gamma)) ≤ Γ.wires`, where `gamma = logb (1 + √2) 2` and `localConst m d` is $ell'(m,d)$; this is the displayed bound with the same constants. `EngineGen.lean` generalizes the engine and Lemma 8 to families of words indexed by a payload, as needed for the programming of the cells, and `Shatter.lean` proves Lemma 19 together with the tail estimates. `GroupsSharp.lean` defines `HardE β m d G`, the statement "$G$ has the bound" with exponent `β` in place of $alpha$ (so `Hard m d G` is `HardE alpha m d G`, `hardE_alpha_iff`), reproves Theorem 13(b)–(e) and Theorem 15 for every `β ≥ 0`, and concludes Corollary 21 as `hardE_sharp_of_factors`: a finite group `G` has `HardE (1 + gamma) m d G` if every nonabelian simple quotient `B ⧸ K` of a subnormal subgroup `B` of `G` receives an injective homomorphism from `A₅`. `ThreeLayer.lean` states Proposition 10 as `three_layer_bound`: for every $N >= 2$ some `Circuit3 6 (Fin N)` computes `blockFnN 2 N` and has `C.wires ^ 4 ≤ 41^4 * 2^24 * N^13` wires, that is $O(N^(13\/4))$. `PrimePower.lean` states Proposition 18 for `GCircuit (p ^ e)` with `p` prime and `e ≥ 1`: `prime_power_word` (no `d`-local circuit computes a nonconstant function of the product of $n >= n_1$ letters of $A_5$) and `prime_power_block` (none computes `blockFnN (d + 1) N` for $N >= N_1$); `Degree.lean` contains the degree calculus, Lucas' theorem in the form used, and the bound `gateK p e` $= e^2 (p-1) p^(e-1) (p-1)$ for one layer of gates.

*Differences from the text.* The formal proof of Theorem 1 is the two-party variant described after the proof of Theorem 2. In the formal four-layer circuit the second layer also contains a gate without wires for the empty set $U$, and the third layer is bounded by $64 g$ wires per gate instead of $60 g$; the bound $27 N$ is unaffected. Thresholds such as $n_0 (m)$ are not explicit in Lean; they come from $log^4 n = o(n)$ and from a comparison of a polynomial with an exponential. The formal proof of Theorem 15 inducts over a maximal proper normal subgroup $N$ of a subnormal subgroup, for which the quotient is simple, instead of over a minimal normal subgroup; this avoids the structure of minimal normal subgroups as direct powers. In the formal proof of Theorem 20 the positions are not sorted into cheap and expensive ones: every paid position of a cell is a run of $rho$ slots, and an offset $r < rho$ chosen by averaging, as in Lemma 8, decides which slot carries the letter (the others hold the identity), which gives the same bound on $abs(R)$; the parameters are $rho = floor((n-1)\/(12 K))$ and $q = floor((n-1)\/(4 K Q))$. The interval $I'$ is a second copy of the word in $I$ rather than its inverse, which is the same since $A$ is an involution. The entropy bound is replaced by the integer inequality $x^K sum_(i <= a) binom(K,i) <= x^a (x+1)^K$, used with $x = 3$ and $x = 63$ (`tail_product`). In the formal Proposition 10 the second layer also has a gate without wires for the empty set, and its wires are bounded by $2^k k dot 3(1+3b)$ instead of $2^(k-1) k dot 3(1+3b)$. In the formal Proposition 18, "degree" is the total degree of a polynomial over $bb(F)_p$ evaluated at the $0\/1$ vector of the bits, and instead of the uniqueness of the multilinear representation the proof uses the alternating sum $sum_t (product_i plus.minus 1) F(t)$ over the cube, which vanishes for degree below $k$ and is $1$ for the conjunction of the $k$ bits.

*Preprocessing.* `Switching/Defs.lean` defines restrictions `ι → Option α` (`none` is a live position), equality terms as lists of pairs of a position and a letter, letter trees `LTree` and the canonical tree `CT`. Lemma 11 is `switching_lemma'` in counting form: for a disjunction `F` of terms of width at most `u` on distinct positions, `A ≥ 2`, `s ≥ 1` and `k * (8 σ^2 u A) ≤ L`, the number of restrictions with exactly `k` live positions under which `F` is not computed by a letter tree of depth less than `s`, multiplied by `A^s`, is at most the number of all restrictions with `k` live positions. It holds for every finite alphabet. `Switching/Rounds.lean` defines `AOCircuit n α`: `S` gates, each an AND or an OR of a list of gates of smaller level and a list of arbitrary predicates of single letters. `ReadsSources Γ C` says that every input wire of the modular circuit `Γ` carries a function of one letter or of the value of one gate of `C`. `theorem12_ceil` is Theorem 12 with the displayed $n'$, $A = ceil((2S)^(1\/t))$ and the displayed bound, for circuits with `C.level g < D` for all gates; the threshold $n_0 (m)$ is that of `headline_local_uniform`. The remark after Theorem 12 is `theorem12_asymptotic`: for $m >= 2$, every $c$, every function $D$ with $D(n) log log n \/ log n -> 0$ and every $epsilon > 0$, for all large $n$ a circuit as in Theorem 12 with $S <= n^c$ gates of levels below $D(n)$ has at least $n^(2 - epsilon)$ wires in its modular part. The formal proof re-centres the surviving letters by conjugations and absorbs the trailing constant into $f$; the bit of the code marks the first query of a batch instead of the last.

*Output gates.* `GCircuit.outP Γ p` is the output $[p(r_"top") != 0]$, optionally negated, for a polynomial `p` over `ZMod m`, and `GCircuit.outSet Γ A` is $[r_"top" in A]$. `engineP` is Theorem 5 with condition (3) replaced by $p(r_"top") != 0$ exactly when $x = lambda(z)$ and with conclusion $2^k <= (1 + sum_(i <= a_0) binom(k,i)) dot ell (m M + 3)^Delta$ for `p.natDegree ≤ Δ`. `headline_outP m hm d hd Δ` gives $c > 0$ and $n_0$, depending on $m$, $d$ and $Delta$, such that the bound $c n^2 \/ (log_2 n)^alpha$ holds for every circuit with $d$-local input wires whose output `outP p`, for some `p` of degree at most $Delta$, computes a nonconstant function of the product of $n$ letters of $A_5$; one can take $c^(-1) = 16384 dot (3 (27 Delta + 16))^alpha dot ell'(m,d)$. `headline_outSet` is the same for an accepting set that is the nonzero set of such a polynomial or the complement of one. For squarefree $m$, `box_poly` gives for every box a polynomial of degree at most $max p_i - 1$ that is nonzero exactly outside the box, `headline_box` is the bound for accepting sets that are boxes or complements of boxes, and `headline_mod_divisor` is the bound for an output gate that compares the top residue modulo a divisor $m'$ of $m$ with one value. Conversely, `nonzeroSet_is_box_compl` shows that for squarefree $m$ the nonzero set of every polynomial over $ZZ_m$ is the complement of a box, and `zero_one_mod_six_no_poly` that no polynomial over $ZZ_6$ has nonzero set ${0,1}$ or its complement. `headline_outP_uniform m hm Δ` is the form of Theorem 2 that is uniform in $d$: the threshold $n_0$ depends only on $m$ and $Delta$, and the bound holds with the constant above for all $d >= 1$ with $2^17 dot 576^d <= n$. The statements for accepting sets and boxes are formalized for fixed $d$, and the extension is formalized for $A_5$ only.

*Proposition 16 and Corollary 17.* A label class is the statement `HasLabelClass G`, the conjunction of `GoodClass` and `SplitTwo` for some set. `hasLabelClass_psl2 hH F` is Proposition 16(b) for `Matrix.ProjectiveSpecialLinearGroup (Fin 2) F` and every finite field `F` with at least four elements. Its only hypothesis is `HasseBoundCubic`: for a finite field $F$ of odd characteristic and $a, c != 0$, $b^2 != 4c$, the equation $y^2 = a x (x^2 + b x + c)$ has at least $abs(F) - 2 sqrt(abs(F))$ solutions in $F^2$. This is the Hasse bound for the curves used in the proof. Characteristic two (`hasLabelClass_psl2_even`) needs no hypothesis. For odd $q >= 17$ (`hasLabelClass_psl2_odd`) the formal proof follows the text with these changes: Macbeath's theorem is not used, because the pairs with traces $(t, t, s)$ and $(0,1,1)$ are constructed from the fact that a sum of two quadratic polynomials has a root over a finite field; conjugacy of elements of equal trace is proved by bringing them to the companion matrix; an element of trace zero is written as a product of two elements of trace zero by the same lemma that inverts an element, in place of the dihedral centralizer; and the conjugating element $b$ is chosen among $b$, $b y$, $b y^2$, which requires $t != 0$ and excludes seven points of the curve instead of five, so the Hasse bound is used for $q >= 17$. For $q = 5, 7, 9, 11, 13$ (`hasLabelClass_psl2_small`) and for $"PSL"(3,3)$ (`hasLabelClass_psl33`) the label class is one conjugacy class, two for $q = 5$, given by explicit matrices, and the conditions of the definition are identities between explicit matrices checked by the kernel; the program `work/smallgroups/search.py` produced the matrices. Simplicity of $"PSL"(2,F)$ is in Mathlib; simplicity of $"PSL"(3,3)$ is a hypothesis of `hasLabelClass_psl33`, which in Corollary 17 is supplied by the minimal simple group itself. `SuzukiFacts G q` records the facts on $"Sz"(q)$ quoted in the proof of Proposition 16(c): $G$ is finite and simple, $q >= 8$ is even, and there are a Sylow $2$-subgroup $F$, a subgroup $V$ of order $q$ consisting of the identity and the involutions of $F$, a cyclic subgroup $H$ of order $q - 1$ normalizing $F$ no nonidentity element of which commutes with a nonidentity element of $F$, and an involution outside $H$ that inverts $H$. `hasLabelClass_of_suzukiFacts` proves Proposition 16(c) for every group with these properties, by the argument of the text.

`MinimalSimple.lean` defines `MinimalSimple T` (a finite nonabelian simple group all of whose proper subgroups are solvable) and proves in `exists_minimalSimple_section` that a finite group that is not solvable has a perfect subgroup $K$ and a solvable normal subgroup $N$ of $K$ with $K \/ N$ minimal simple; here $K$ is a non-solvable subgroup of least order and $N$ a maximal proper normal subgroup of $K$, which replaces the largest solvable normal subgroup of the text. `hard_of_minimalSimple` concludes that every finite group has the bound if every minimal simple group has it, by Theorem 13(c), (d) and Theorem 15. `corollary17 thompson hasse m hm d hd G` is Corollary 17 for every finite group `G`. Its hypotheses are `HasseBoundCubic` and `ThompsonClassification`: every minimal simple group is isomorphic to $"PSL"(2,F)$ for a finite field $F$ with at least four elements, or to $"PSL"(3,3)$, or satisfies `SuzukiFacts` for some $q$. The latter combines \[13, Corollary 1\] with the structure of the Suzuki groups, since Mathlib does not contain these groups.

*Proposition 16(a).* `proposition16_a` states that each group of the list has a label class. In every case the label class is a single conjugacy class, given by a representative, and inverses, the two decompositions of the definition and generation are identities between explicit elements that the kernel checks; these classes are smaller than the maximal ones found by `groups/label_class_search.py`. The alternating groups are `alternatingGroup (Fin n)` for $n = 5, 6, 7, 8$. The groups $"PSL"(2,q)$ are `Matrix.ProjectiveSpecialLinearGroup (Fin 2) F` for an arbitrary field `F` with $q$ elements, for the seventeen listed $q$; for these the Hasse bound is not used (`hasLabelClass_psl2_of_listedQ`). For $"PSL"(3,3)$ and $"PSL"(3,4)$ generation is deduced from simplicity, which Mathlib does not contain for these two groups and which is a hypothesis of `proposition16_a`. Mathlib does not contain $M_(11)$, $"PSU"(3,3)$ and $"Sz"(8)$. The formal statements concern the subgroups `M11`, `PSU33` and `Sz8` of the symmetric groups on $11$, $28$ and $65$ points generated by two explicit permutations each (`PermGroups.lean`): for $M_(11)$ a pair $a$, $b$ of orders $2$ and $4$ with $a b$ of order $11$, for $"PSU"(3,3)$ and $"Sz"(8)$ pairs taken from the actions on the isotropic points and on the ovoid constructed in `groups/groups_more.py`. The orders $7920$, $6048$ and $29120$ of these three groups are proved in Lean (`card_M11`, `card_PSU33`, `card_Sz8` in `PermOrders.lean`) from a stabilizer chain whose transversals and sifting identities the kernel checks, with bases of $4$, $3$ and $3$ points and orbit lengths $11, 10, 9, 8$; $28, 27, 8$; and $65, 64, 7$. The group `M11` is proved sharply $4$-transitive on its $11$ points (`M11_sharply_four_transitive`); its identification with the Mathieu group then rests on the classical theorem, going back to Jordan, that a sharply $4$-transitive group of degree $11$ is unique, which is not formalized. For `PSU33` and `Sz8` the identification with the named groups rests on the constructions from which the generators were computed, the unitary transvections of a Hermitian form on $bb(F)_9^3$ acting on its $28$ isotropic points and the matrix generators of the Suzuki group acting on the $65$ points of the ovoid; these constructions are described in `PermGroups.lean` and are not formalized. The orders are not used in the proofs of the label classes. For these three groups generation is proved by writing the generators as products of elements of the class.

*Scope.* Not formalized: the Hasse bound, Thompson's classification and the structure of the Suzuki groups, which are hypotheses as described; the simplicity of $"PSL"(3,3)$ and $"PSL"(3,4)$, a hypothesis of `proposition16_a`; and the identification of the three permutation groups above with $M_(11)$, $"PSU"(3,3)$ and $"Sz"(8)$ beyond what is stated there.

= References

\[1\] A. Chattopadhyay, N. Goyal, P. Pudlák and D. Thérien. #link("https://doi.org/10.1109/FOCS.2006.46")[_Lower bounds for circuits with $MOD_m$ gates._] FOCS, 2006, pp. 709–718. \
\[2\] D. A. Barrington. _Bounded-width polynomial-size branching programs recognize exactly those languages in $"NC"^1$._ Journal of Computer and System Sciences 38(1), 1989, pp. 150–164. \
\[3\] E. Allender and M. Koucký. #link("https://doi.org/10.1145/1706591.1706594")[_Amplifying lower bounds by means of self-reducibility._] Journal of the ACM 57(3), 2010. \
\[4\] V. Krishan and J. Sarma. #link("https://arxiv.org/abs/2607.10236")[_On $"CC"^0$ lower bounds for AND via torus polynomials._] arXiv:2607.10236, 2026. \
\[5\] B. Pago. #link("https://arxiv.org/abs/2604.04760")[_Optimal lower bounds for symmetric modular circuits._] arXiv:2604.04760, 2026. \
\[6\] L. Babai, N. Nisan and M. Szegedy. _Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs._ Journal of Computer and System Sciences 45(2), 1992, pp. 204–232. \
\[7\] V. Grolmusz. #link("https://doi.org/10.37236/1493")[_Low rank co-diagonal matrices and Ramsey graphs._] Electronic Journal of Combinatorics 7, 2000, R15. \
\[8\] J.-Y. Cai and R. J. Lipton. _Subquadratic simulations of balanced formulae by branching programs._ SIAM Journal on Computing 23(3), 1994, pp. 563–572. \
\[9\] J. Håstad. _Almost optimal lower bounds for small depth circuits._ STOC, 1986, pp. 6–20. \
\[10\] A. A. Razborov. _Bounded arithmetic and lower bounds in Boolean complexity._ In Feasible Mathematics II, Birkhäuser, 1995, pp. 344–386. \
\[11\] P. M. Idziak, P. Kawałek and J. Krzaczkowski. #link("https://arxiv.org/abs/2106.02947")[_Complexity of modular circuits._] LICS, 2022. \
\[12\] D. A. M. Barrington and D. Thérien. #link("https://doi.org/10.1145/48014.63138")[_Finite monoids and the fine structure of $"NC"^1$._] Journal of the ACM 35(4), 1988, pp. 941–952. \
\[13\] J. G. Thompson. #link("https://doi.org/10.1090/S0002-9904-1968-11953-6")[_Nonsolvable finite groups all of whose local subgroups are solvable._] Bulletin of the American Mathematical Society 74(3), 1968, pp. 383–437. \
\[14\] A. M. Macbeath. _Generators of the linear fractional groups._ In Number Theory, Proceedings of Symposia in Pure Mathematics 12, American Mathematical Society, 1969, pp. 14–32. \
\[15\] M. Suzuki. _On a class of doubly transitive groups._ Annals of Mathematics 75(1), 1962, pp. 105–145. \
\[16\] L. Héthelyi, E. Horváth and F. Petényi. #link("https://arxiv.org/abs/1404.1523")[_The depth of subgroups of Suzuki groups._] arXiv:1404.1523, 2014. \
\[17\] N. Sauer. #link("https://doi.org/10.1016/0097-3165(72)90019-2")[_On the density of families of sets._] Journal of Combinatorial Theory, Series A 13(1), 1972, pp. 145–147.
