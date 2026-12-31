#set document(title: "One bit of a product in S4 needs nearly quadratic wires in three layers of composite modular gates", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let MOD = math.op("MOD")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[One bit of a product in $S_4$ needs nearly quadratic wires \ in three layers of composite modular gates]

Daniel Berlin \
20 December 2026]

*Abstract.* Let $B(g) = [g(0) in {1,3}]$ for a permutation $g$ of ${0,1,2,3}$. For every $n >= 1$ the bit $B(w_1 w_2 dots.c w_n)$ of a product of $n$ elements of the symmetric group $S_4$ is computed by a circuit of three layers of gates that sum modulo $6$ with exactly $n^2 + 3n$ wires. Fix a modulus $m >= 2$ and $d >= 1$, and let $f : S_4 -> {0,1}$ be any function that is not constant on some coset of the Klein four-group, for example $f = B$. Every circuit with at most three layers of gates that sum modulo $m$, in which every input wire carries an arbitrary function of $d$ letters, wires may skip layers and the output gate tests one residue, needs at least $c n^2 \/ 2^(C sqrt(log_2 n))$ wires to compute $f(w_1 dots.c w_n)$, for all $n >= n_0$; here $C$ is an absolute constant, any $C > 2 sqrt(2) log_2 6 = 7.31...$ will do, and $c > 0$ and $n_0$ depend only on $m$, $d$ and $C$. So for the solvable group $S_4$ and the modulus $6$ one fixed property of the product has depth-three circuits of quadratic size and needs $n^(2-o(1))$ wires at depth three. This answers a question of the companion paper \[1, Problem 5\]. The functions $f$ that are constant on all cosets of the Klein four-group are properties of a product in $S_3$, and for these we give circuits over $ZZ_6$ with $O(n^(3\/2))$ wires. The bounds concern three layers only and separate no complexity classes; the lower bound is asymptotic and is nontrivial only for $n$ beyond about $2^(98)$. Theorem 1, the general lower bound with the constant $7.31...$, the $O(n^(3\/2))$ bound for $S_3$ and the numbers of the effective range have been formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/solvable-wires")]

= Results

A $MOD_m$ gate sums its inputs modulo $m$ and outputs one bit depending on the residue. For circuits of such gates with a composite modulus only slightly superlinear lower bounds on the number of wires are known in general: depth three requires $delta n lambda_2 (n)$ wires for AND and for $MOD_q$ with $q$ coprime to $m$, where $lambda_2$ is the iterated logarithm, by Chattopadhyay, Goyal, Pudlák and Thérien \[2, Theorem 3\].

The companion paper \[1\] proves that three layers of $MOD_m$ gates need $c n^2 \/ (log n)^(2.58)$ wires for the word problem of $A_5$, and the same for every finite group $G$ and every property of the product that is not constant on some coset of the last term $G^((infinity))$ of the derived series of $G$. The remaining properties are properties of a word over the solvable group $G \/ G^((infinity))$. For a solvable group, products are computed by circuits of modular gates of constant depth and polynomial size for a suitable modulus \[3\], and the method of \[1\], which uses conjunction words of polynomial length over a perfect group, does not apply. The paper asks \[1, Problem 5\]:

#block(inset: (left: 1.5em, right: 1.5em))[_Is there a finite solvable group $G$, a modulus $m$ and a property of the product of $n$ elements of $G$ that is computable by circuits of depth three over $ZZ_m$ of polynomial size but requires $n^(1+epsilon)$ wires in such circuits?_]

This paper answers the question affirmatively, with $G = S_4$, $m = 6$, a circuit of quadratic size, and every $epsilon < 1$.

*The model.* It is the model of \[1\]. Inputs are words $w in G^n$ over a finite group $G$. A circuit has bottom gates, middle gates and one top gate. Every gate $g$ has a _residue_ $r_g in ZZ_m$, the sum of the values arriving on its incoming wires. There are three kinds of wires.

- An _input wire_ enters any gate and carries $phi(w)$, where $phi$ is an arbitrary function into $ZZ_m$ that depends on at most $d$ positions of the input. We call such wires $d$-local. For $d = 1$ the wire reads one letter. A wire carrying a constant is $0$-local.
- A wire from a bottom gate $g$ enters a middle gate or the top gate and carries $psi(r_g)$ for an arbitrary function $psi : ZZ_m -> ZZ_m$.
- A wire from a middle gate $g$ enters the top gate and carries $psi(r_g)$, again with $psi$ arbitrary.

The output is the bit $[r_"top" != a]$ for a fixed $a in ZZ_m$, or its negation. The _size_ is the number of wires. Parallel wires are counted separately. Gates of the two lower layers may thus have arbitrary accepting sets and weights, and only the output gate is restricted: it compares its residue with a single value.

*Conventions.* The group $S_4$ acts on ${0,1,2,3}$, permutations are composed as functions, $(g h)(i) = g(h(i))$, and the product of a word is $w_1 w_2 dots.c w_n$, so that $w_n$ acts first. $V$ denotes the Klein four-group, which consists of the identity and the three products of two disjoint transpositions; it is normal in $S_4$ and $S_4 \/ V tilde.equiv S_3$. Put
$ B(g) = [g(0) in {1, 3}]. $

*Theorem 1 (upper bound).* For every $n >= 1$ there is a circuit of depth three over $ZZ_6$ with $1$-local input wires, $n$ bottom gates, $n$ middle gates, output $[r_"top" != 0]$ and exactly $n^2 + 3n$ wires that computes $B(w_1 w_2 dots.c w_n)$ for all $w in S_4^n$.

For the lower bound put, for integers $b >= 1$, $d >= 1$ and $m >= 2$,
$ P(b) = 2 + 3^b (1 + 2b (1 + 4 dot 2^b)), quad ell = ceil(log_2 m), quad Q = 3 dot 2^d - 2, $
$ A = (2^(d+1) - 1) 2^d ell (d+1) + d, quad K(m,d) = 16 Q A d + 2 ell m. $

*Theorem 2 (lower bound).* Let $m >= 2$ and $d >= 1$. There is $n_0 = n_0 (m,d)$ such that for all $n >= n_0$ the following holds. Let $f : S_4 -> {0,1}$ be a function that is not constant on some coset of $V$. Every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 w_2 dots.c w_n)$ for all $w in S_4^n$ has at least
$ n^2 / (K(m,d) dot P(b)^2), quad b = ceil(sqrt(2 log_2 n)), $
wires. Since $P(b) <= 12 b dot 6^b$, this is at least $n^2 \/ 2^((2 sqrt(2) log_2 6 + o(1)) sqrt(log_2 n))$, where $2 sqrt(2) log_2 6 = 7.311...$ and the $o(1)$ is absolute; the modulus and $d$ enter only through $K(m,d)$ and $n_0$.

For $m = 6$ and $d = 1$ we have $K = 2404$. The function $B$ satisfies the hypothesis, because $B$ is $0$ at the identity and $1$ at the element $(0 thin 1)(2 thin 3)$ of $V$. The model, the modulus and the function are the same in Theorems 1 and 2.

*Corollary 3.* The answer to \[1, Problem 5\] is yes: for the solvable group $S_4$, the modulus $m = 6$ and the property $B$, circuits of depth three over $ZZ_6$ with $1$-local input wires compute $B(w_1 dots.c w_n)$ with $n^2 + 3n$ wires, and every such circuit has at least $n^2 \/ 2^(O(sqrt(log n)))$ wires. In particular for every $epsilon < 1$ it has more than $n^(1+epsilon)$ wires for all sufficiently large $n$.

The lower bound is not of the form $Omega(n^2)$, and we do not know whether $Omega(n^2)$ holds.

*Functions that are constant on the cosets of $V$.* If $f$ is constant on every coset of $V$, then $f(w_1 dots.c w_n)$ depends only on the product of the images of the letters in $S_4 \/ V tilde.equiv S_3$. Here the cost is smaller.

*Proposition 4.* Let $f : S_4 -> {0,1}$ be constant on every coset of $V$. For every $n >= 1$ there is a circuit of depth three over $ZZ_6$ with $1$-local input wires and output $[r_"top" != 0]$ that computes $f(w_1 dots.c w_n)$ for all $w in S_4^n$ with at most $2 n beta + n + (6 beta^2 + 2 beta + 2)(2 beta + 4)$ wires, where $beta = ceil(sqrt(n))$. This is $O(n^(3\/2))$.

So for the modulus $6$ and $1$-local input wires the $2^(24)$ functions on $S_4$ fall into two classes: those constant on the cosets of $V$ have depth-three circuits with $O(n^(3\/2))$ wires, and all others need $n^(2-o(1))$ wires. Proposition 4 is proved in Section 6; it is also checked in Lean (Section 8).

*Why $S_4$.* The derived series of $S_4$ is $S_4 > A_4 > V > 1$, so $S_4$ has derived length three. The proof of Theorem 2 uses all three layers: transpositions select, three-cycles carry the data that is selected, and elements of $V$ carry the result (see below). It is a standard fact, which we do not prove here, that every group of order less than $24$ is metabelian and that $S_4$ and $"SL"(2,3)$ are the two groups of order $24$ of derived length three. We prove no lower bound for a metabelian group, and Proposition 4 shows that for $S_3$ the truth is at most $O(n^(3\/2))$.

*How the proof of Theorem 2 works.* As in \[1\], the input is restricted to a family of words indexed by a _row_ and by buffers of bits, and a circuit with few wires is shown to compute, on a combinatorial rectangle, a matrix over $ZZ_m$ that is nonzero exactly on the diagonal and is a sum of few products of a function of the row and a function of the column; a counting argument (Lemma 12) bounds the number of rows of such a matrix.

The new ingredient is the family of words. A row is a vector $x in [J]^b$ with $J = 2^b$, so there are $2^(b^2) >= n^2$ rows. The buffers encode a table $Y$ of $b J$ elements of $bb(F)_3$, far fewer than the logarithm of the number of rows would suggest. Write $r$ for a three-cycle, $T$ for a transposition with $T r T = r^(-1)$, and $v$ for an element of $V$. The commutator of $T^e$ and $r^y$ is $r^(e y)$. Hence a product of $J$ such commutators, in which the row supplies the exponents $e_j = [x_i = j]$ and the buffers supply $y_j = Y_(i j)$, evaluates to $r^(Y_(i, x_i))$: the row _looks up_ one entry of the table. A product over all $a in bb(F)_3^b$ of conjugates of $v$ by $r^(a dot z)$, with $z_i = 1 - Y_(i, x_i)$, equals $v$ if $z = 0$ and the identity otherwise. This costs $3^b$ lookups per chunk, which is why the bound loses the factor $P(b)^2 = 2^(O(sqrt(log n)))$. When $Y$ is the table with $Y_(i j) = [y_i = j]$ for a row $y$, the word evaluates to $v$ exactly when $x = y$.

A buffer realizes a table entry as a sum modulo $3$ of products of $d+1$ bits, each bit on a separate letter, so that a $d$-local wire misses one of $d+1$ parties. After the residues of the bottom gates that are touched by the row have been fixed, the buffers form a dense cylinder intersection. A discrepancy bound for characters of $bb(F)_3$ (Lemma 10) shows that this set still realizes _every_ table $Y in bb(F)_3^(b J)$, in particular the $2^(b^2)$ tables of the rows. This is possible because the number of trits is only $b J = 2^(O(sqrt(log n)))$, while each buffer has $n^(1-o(1))$ independent blocks.

*Provenance.* The statements of Theorems 1 and 2, the circuit of Theorem 1, the words of Section 3 and the strategy of the proof of Theorem 2 are due to the automated research agents of the project from which this repository originates; they were refereed by further agents, and Proposition 4 is from the same source. The proofs were written out anew for this paper and for the Lean development. They differ from the original sketches in four points, none of which changes the statement: the words contain no inverted subwords; row positions are chosen by one common offset as in \[1, Lemma 8\]; buffer places read by row wires are switched off instead of moving letters; and the touched residues are fixed party by party, which gives a cylinder intersection and avoids characters of $ZZ_m$. Lemma 10 has the constant $1 - 2^(-h)$ at the exponent $2^(h-1)$.

= The group $S_4$ and the upper bound

Let $bb(F)_4 = {0, 1, omega, omega^2}$ with $omega^2 = omega + 1$. We identify the points $0, 1, 2, 3$ with $0, 1, omega, omega^2$ in this order. For $u in bb(F)_4$, $c in ZZ_3$ and $s in ZZ_2$ let
$ gamma_(u,c,s) : z |-> u + omega^c z^(2^s). $

*Lemma 5.* The $24$ maps $gamma_(u,c,s)$ are distinct permutations of $bb(F)_4$, so they are all of $S_4$. They compose by
$ gamma_(u,c,s) gamma_(u',c',s') = gamma_(u'', c'', s''), quad u'' = u + omega^c u'^(2^s), quad c'' = c + (-1)^s c', quad s'' = s + s'. $
The translations $gamma_(u,0,0)$ form $V$. With $r = gamma_(0,1,0)$, $T = gamma_(0,0,1)$ and $v = gamma_(1,0,0)$ we have $r = (1 thin 2 thin 3)$, $T = (2 thin 3)$, $v = (0 thin 1)(2 thin 3)$, $T^2 = 1$ and $T r^c T = r^(-c)$. Finally $B(g) = pi(g(0))$, where $pi(alpha + beta omega) = alpha$ for $alpha, beta in bb(F)_2$.

*Proof.* The Frobenius map $z |-> z^2$ is an automorphism of $bb(F)_4$, so each $gamma_(u,c,s)$ is a bijection. The triple is recovered from the map: $u$ is the image of $0$, then $omega^c$ is the image of $1$ minus $u$, and $s = 0$ exactly when $omega$ is sent to $u + omega^(c+1)$. The composition formula follows from $(u' + omega^(c') z^(2^(s')))^(2^s) = u'^(2^s) + omega^((-1)^s c') z^(2^(s+s'))$, because squaring is additive and maps $omega$ to $omega^2 = omega^(-1)$. The translations by nonzero elements have order two and no fixed points, so they are the three products of two disjoint transpositions. The remaining assertions are read off from $omega dot 1 = omega$, $omega dot omega = omega^2$, $omega dot omega^2 = 1$, $omega^2 = omega + 1$ and $pi(1) = pi(omega^2) = 1$, $pi(0) = pi(omega) = 0$. $square$

*Proof of Theorem 1.* Let the letters be $w_i = gamma_(u_i, c_i, s_i)$ for $i = 1, dots, n$. Put
$ p_i = sum_(j < i) s_j in ZZ_2, quad C_i = sum_(j < i) (-1)^(p_j) c_j in ZZ_3. $
By Lemma 5 and induction the prefix $w_1 dots.c w_(i-1)$ has the linear part $z |-> omega^(C_i) z^(2^(p_i))$, and therefore
$ (w_1 dots.c w_n)(0) = U := sum_(i=1)^n omega^(C_i) u_i^(2^(p_i)). $
For $u != 0$ let $a(u) in ZZ_3$ be defined by $u = omega^(a(u))$, and let $a(0) = 0$. Put $a_i = a(u_i)$ and $e_i = C_i + (-1)^(p_i) a_i in ZZ_3$. If $u_i != 0$, the $i$-th summand of $U$ is $omega^(e_i)$. Since $pi$ is additive and $pi(omega^e) = 1$ exactly when $e != 1$,
$ B(w_1 dots.c w_n) = pi(U) = abs({i : u_i != 0 "and" e_i != 1}) mod 2. $
Since $p_i = p_(i-1) + s_(i-1)$ and $C_i = C_(i-1) + (-1)^(p_(i-1)) c_(i-1)$, we get for $i >= 2$
$ e_i - e_(i-1) = (-1)^(p_i) D_i, quad D_i = (-1)^(s_(i-1)) (c_(i-1) - a_(i-1)) + a_i, $
and $e_1 = a_1 =: D_1$.

We identify $ZZ_6$ with $ZZ_2 times ZZ_3$; the residue $3 p + 2 t$, for $p in ZZ_2$ and $t in ZZ_3$, determines $p$ and $t$.

_Bottom gates._ For each $i$ a gate $beta_i$ with residue $3 p_i + 2 D_i$. It receives one wire from each position $j <= i$: the wire from $j < i - 1$ carries $3 s_j$; the wire from $i - 1$ carries $3 s_(i-1) + 2 (-1)^(s_(i-1)) (c_(i-1) - a_(i-1))$; the wire from $i$ carries $2 a_i$. These are $i$ wires, each a function of one letter.

_Middle gates._ For each $i$ a gate $mu_i$ that receives from each $beta_j$ with $j <= i$ a wire carrying $2 (-1)^(p_j) D_j$, a function of the residue of $beta_j$, and from position $i$ an input wire carrying $3 [u_i != 0]$. Its residue is $3 [u_i != 0] + 2 e_i$, by the telescoping sum. These are $i + 1$ wires.

_Top gate._ It receives from each $mu_i$ one wire that carries $3$ if the residue $3 phi + 2 e$ of $mu_i$ has $phi = 1$ and $e != 1$, and $0$ otherwise. Its residue is $3 B(w_1 dots.c w_n)$, which is nonzero exactly when $B = 1$.

The number of wires is $sum_(i=1)^n i + sum_(i=1)^n (i+1) + n = n^2 + 3n$. $square$

= Words over $S_4$

Let $r$, $T$, $v$ be as in Lemma 5, and for $c in ZZ_3$ let $v_c = r^c v r^(-c)$, the translation by $omega^c$. For a bit $e$ we write $T^e$, and for $y in ZZ_3$ we write $r^y$.

*Lemma 6 (conjunction block).* For $c in ZZ_3$ and bits $z_1, dots, z_h$ define words by $beta_1 (c) = r^(c z_1)$ and
$ beta_(u+1) (c) = beta_u (-c) dot T^(z_(u+1)) dot beta_u (c) dot T^(z_(u+1)). $
Then $beta_h (c)$ consists of $3 dot 2^(h-1) - 2$ letters, each of which is a function of one of the bits, every bit occurs, and the product of $beta_h (c)$ is $r^(c z_1 z_2 dots.c z_h)$.

*Proof.* The length satisfies $Q_1 = 1$ and $Q_(u+1) = 2 Q_u + 2$. Let $y = c z_1 dots.c z_u$ and assume that $beta_u (plus.minus c)$ has the product $r^(plus.minus y)$. If $z_(u+1) = 0$ the product of $beta_(u+1) (c)$ is $r^(-y) r^y = 1$. If $z_(u+1) = 1$ it is $r^(-y) T r^y T = r^(-y) r^(-y) = r^y$, because $r$ has order three. $square$

*Lemma 7 (lookup gate).* For a bit $e$ and $y in ZZ_3$, $T^e r^y T^e r^(-y) = r^(e y)$.

*Proof.* For $e = 0$ both sides are $1$. For $e = 1$ the left side is $r^(-y) r^(-y) = r^y$. $square$

*Lemma 8 (translation word).* Let $b >= 0$ and $z in bb(F)_3^b$. The product of the elements $v_(a dot z)$ over all $a in bb(F)_3^b$, in any order, is $v$ if $z = 0$ and the identity if $z != 0$. Here $a dot z = sum_i a_i z_i$.

*Proof.* The elements $v_c$ are translations, so they commute, and the product is the translation by $sigma = sum_a omega^(a dot z) in bb(F)_4$. If $z = 0$ then $sigma = 3^b dot 1 = 1$, as $3^b$ is odd. Let $z_i != 0$, and let $epsilon$ be the $i$-th unit vector. The substitutions $a |-> a + epsilon$ and $a |-> a + 2 epsilon$ are bijections of $bb(F)_3^b$, hence
$ 3 sigma = sum_a (omega^(a dot z) + omega^(a dot z + z_i) + omega^(a dot z + 2 z_i)) = sum_a omega^(a dot z) (1 + omega + omega^2) = 0, $
and $3 sigma = sigma$ in characteristic two. $square$

*Lemma 9 (orientation).* Let $f : S_4 -> {0,1}$ be not constant on some coset of $V$, and let $nu in {0,1}$. There are $l, s in S_4$ with $f(l s) = nu$ and $f(l v s) = 1 - nu$.

*Proof.* There are $g_0, g_1$ in one coset of $V$ with $f(g_0) = nu$ and $f(g_1) = 1 - nu$. Then $k = g_1 g_0^(-1)$ is a nonidentity element of $V$. The three such elements are $v_0 = v$, $v_1$ and $v_2$, which are conjugates of $v$ by powers of $r$. Choose $l$ with $l v l^(-1) = k$ and put $s = l^(-1) g_0$. Then $l s = g_0$ and $l v s = k g_0 = g_1$. $square$

*The logical word.* Fix $b >= 1$ and $J = 2^b$. A _row_ is $x in [J]^b$, where $[J] = {0, dots, J-1}$. A _table_ is $Y in bb(F)_3^([b] times [J])$. For $c in ZZ_3$ and $i in [b]$ let
$ lambda_i (c) = product_(j in [J]) T^([x_i = j]) dot r^(c Y_(i j)) dot T^([x_i = j]) dot r^(-c Y_(i j)). $
By Lemma 7 its value is $r^(c Y_(i, x_i))$. For $a in bb(F)_3^b$ and a sign let
$ R_a^(plus.minus) = product_(i in [b]) r^(plus.minus a_i) dot lambda_i (minus.plus a_i), $
with the value $r^(plus.minus a dot z)$, where $z_i = 1 - Y_(i, x_i)$. Finally, for $l, s in S_4$,
$ cal(W)(x, Y) = l dot product_(a in bb(F)_3^b) (R_a^+ dot v dot R_a^-) dot s. $
The factor for $a$ has the value $v_(a dot z)$. By Lemma 8,
$ cal(W)(x, Y) = l v s "if" Y_(i, x_i) = 1 "for all" i, quad cal(W)(x, Y) = l s "otherwise". quad quad (1) $
The _table of a row_ $y$ is $tau(y)_(i j) = [y_i = j]$. For $Y = tau(y)$ we have $Y_(i, x_i) = [x_i = y_i]$, so
$ cal(W)(x, tau(y)) = l v s "if" x = y, quad cal(W)(x, tau(y)) = l s "if" x != y. quad quad (2) $
We stress that (1) holds for all tables; an arbitrary table may accept several rows, and only the tables $tau(y)$ are used in the counting argument.

As a sequence of letters, $cal(W)$ consists of the two letters $l$ and $s$ and, for every $a$, of one letter $v$ and two words $R_a^(plus.minus)$, each with $b$ letters $r^(plus.minus a_i)$, $2 b J$ letters $T^([x_i = j])$ and $2 b J$ letters $r^(plus.minus a_i Y_(i j))$. These are
$ P(b) = 2 + 3^b (1 + 2b (1 + 4 J)) $
letters, which we call _slots_: $2 + 3^b (1 + 2b)$ constant slots, $3^b dot 4 b J$ _row slots_ $T^([x_i = j])$ and $3^b dot 4 b J$ _column slots_ $r^(c Y_(i j))$ with $c in ZZ_3$.

= The engine

*Lemma 10 (phases against cylinder intersections).* Let $zeta = e^(2 pi i \/ 3)$. Let $Pi$ be a finite set, $h >= 1$, $T = 2^(h-1)$, and let $z = (z_1, dots, z_h)$ range over $({0,1}^Pi)^h$. For $l <= h$ let $phi_l$ be a complex-valued function of $z$ with $abs(phi_l) <= 1$ that does not depend on $z_l$. Let $kappa : Pi -> bb(F)_3$, let $M = {p : kappa(p) != 0}$ and
$ F_kappa (z) = zeta^(sum_(p in Pi) kappa(p) product_(l <= h) z_l (p)). $
Then
$ abs(sum_z product_(l <= h) phi_l (z) dot F_kappa (z))^T dot (2T)^abs(M) <= 2^(abs(Pi) h T) dot (2T - 1)^abs(M). $

*Proof.* Write $Z = {0,1}^Pi$. For $h = 1$ the function $phi_1$ is a constant of modulus at most $1$, and $sum_(z_1) F_kappa (z_1) = product_(p in Pi) (1 + zeta^(kappa(p)))$. A factor with $kappa(p) = 0$ is $2$; a factor with $kappa(p) != 0$ is $1 + zeta^(plus.minus 1) = -zeta^(minus.plus 1)$, of modulus $1$. So the sum has modulus at most $2^(abs(Pi) - abs(M))$, which is the claim for $T = 1$.

Assume the claim for $h$ parties and consider $h + 1$ parties $z_0, z' = (z_1, dots, z_h)$. Since $phi_0$ does not depend on $z_0$, the sum is $S = sum_(z') phi_0 (z') G(z')$ with $G(z') = sum_(a in Z) Psi(a, z') F_kappa (a, z')$ and $Psi = product_(l >= 1) phi_l$. By the Cauchy–Schwarz inequality
$ abs(S)^2 <= abs(Z)^h sum_(z') abs(G(z'))^2 = abs(Z)^h sum_(a, a' in Z) S(a, a'), quad S(a,a') = sum_(z') Psi(a,z') overline(Psi(a',z')) F_kappa (a,z') overline(F_kappa (a',z')). $
Now $F_kappa (a,z') overline(F_kappa (a',z')) = F_(kappa_(a,a')) (z')$, where $kappa_(a,a') (p) = kappa(p) (a(p) - a'(p))$ and on the right $F$ refers to the $h$ parties $z'$. The support of $kappa_(a,a')$ is $M(a,a') = {p in M : a(p) != a'(p)}$. For fixed $a, a'$ and $l >= 1$ the function $phi_l (a, dot) overline(phi_l (a', dot))$ has modulus at most $1$ and does not depend on $z_l$. By the induction hypothesis, with $T = 2^(h-1)$,
$ abs(S(a,a'))^T <= abs(Z)^(h T) ((2T-1)/(2T))^abs(M(a,a')). $
By the power mean inequality, $(sum_(a,a') abs(S(a,a')))^T <= abs(Z)^(2(T-1)) sum_(a,a') abs(S(a,a'))^T$. For a real $t$ the sum $sum_(a,a') t^abs(M(a,a'))$ factors over the coordinates $p in Pi$: a coordinate outside $M$ contributes $4$ and a coordinate of $M$ contributes $2 + 2t$. With $t = (2T-1)\/(2T)$ this gives $abs(Z)^2 ((4T-1)\/(4T))^abs(M)$. Altogether
$ abs(S)^(2T) <= abs(Z)^(h T) dot abs(Z)^(2(T-1)) dot abs(Z)^(h T) dot abs(Z)^2 ((4T-1)/(4T))^abs(M) = abs(Z)^((h+1) 2T) ((4T-1)/(4T))^abs(M), $
which is the claim for $h+1$ parties. $square$

This is the bound of Babai, Nisan and Szegedy \[4\] for the generalized inner product, with characters of $bb(F)_3$ in place of signs. The functions $phi_l$ may be arbitrary bounded functions; no independence between them is used.

*Labels.* Fix $h >= 1$, $k$ and $q$. A _party_ is $z_l in {0,1}^([k] times [q])$, and $z = (z_1, dots, z_h)$. Fix a set of _live_ places in $[k] times [q]$; the other places are _dead_, and $n_"dead"$ is their number. The _label of_ $z$ is the vector $Y(z) in bb(F)_3^k$ with
$ Y(z)_i = sum_(j : (i,j) "live") product_(l <= h) z_l (i,j) mod 3. $

*Lemma 11 (all labels).* For $l <= h$ let $E_l$ be a set of $z$ whose indicator does not depend on $z_l$, and let $E = inter.big_l E_l$. Let $T = 2^(h-1)$ and $A = q - n_"dead"$, and let $Delta$ be a positive integer with $abs(E) >= 2^(h k q) \/ Delta$ and
$ (Delta dot 3^k)^T dot (2T-1)^A < (2T)^A. $
Then for every $y in bb(F)_3^k$ there is $z in E$ with $Y(z) = y$.

*Proof.* For $lambda in bb(F)_3^k$ let $t_lambda = sum_(z in E) zeta^(lambda dot Y(z))$. We have $zeta^(lambda dot Y(z)) = F_kappa (z)$ in the notation of Lemma 10, with $Pi = [k] times [q]$ and $kappa(i,j) = lambda_i$ if $(i,j)$ is live and $kappa(i,j) = 0$ otherwise. If $lambda != 0$, say $lambda_i != 0$, then the support of $kappa$ contains the live places of row $i$, which are at least $A$. Lemma 10, applied with the indicators of the sets $E_l$, gives, as $(2T-1)\/(2T) <= 1$,
$ abs(t_lambda)^T dot (2T)^A <= 2^(h k q T) (2T-1)^A <= (Delta abs(E))^T (2T-1)^A. $
Multiplying by $(Delta 3^k)^T$ and using the hypothesis, $(abs(t_lambda) Delta 3^k)^T (2T)^A < (Delta abs(E))^T (2T)^A$, so $abs(t_lambda) dot 3^k < abs(E)$ for every $lambda != 0$. By the orthogonality of the characters of $bb(F)_3^k$, for every $y$
$ 3^k dot abs({z in E : Y(z) = y}) = sum_lambda zeta^(-lambda dot y) t_lambda = abs(E) + sum_(lambda != 0) zeta^(-lambda dot y) t_lambda, $
and the last sum has modulus less than $(3^k - 1) abs(E) \/ 3^k < abs(E)$. So the left side is positive. $square$

*Lemma 12 (diagonal matrices \[1, Lemma 7\]).* Let $K$ be a finite commutative ring, $Lambda$ a finite set, and let $u_i, v_i : Lambda -> K$ for $i in I$. If the matrix $D(x,y) = sum_(i in I) u_i (x) v_i (y)$ is nonzero on the diagonal and zero elsewhere, then $2^abs(Lambda) <= abs(K)^abs(I)$.

*Proof.* For $S subset.eq Lambda$ let $sigma_S = (sum_(y in S) v_i (y))_(i in I) in K^I$. Then $sum_i u_i (x) sigma_S (i) = sum_(y in S) D(x,y)$, which is $D(x,x) != 0$ if $x in S$ and $0$ otherwise. Hence $sigma_S$ determines $S$, and there are $2^abs(Lambda)$ sets $S$. $square$

The diagonal entries need not be units; for example a diagonal with entries $2$ and $3$ in $ZZ_6$ is allowed.

Let $Omega$ be any set of inputs. In the next theorem a circuit is as in Section 1, except that an input wire may carry an arbitrary function $Omega -> ZZ_m$. Write $ell = ceil(log_2 m)$, and let $M$ be the number of wires from middle gates to the top gate.

*Theorem 13 (engine).* Let $X$ be a finite set of rows, $tau : X -> bb(F)_3^k$, and let $omega(x, z) in Omega$ be a family of inputs, for $x in X$ and $z in ({0,1}^([k] times [q]))^h$. Let $R$ be a set of input wires such that

+ the value of every wire in $R$ on $omega(x,z)$ does not depend on $z$;
+ for every input wire $e in.not R$ there is a party $l(e)$ such that the value of $e$ on $omega(x,z)$ depends neither on $x$ nor on $z_(l(e))$;
+ for all $x, y in X$ and all $z$ with $Y(z) = tau(y)$, the top residue on $omega(x,z)$ differs from $a$ if and only if $x = y$.

If, with $T = 2^(h-1)$,
$ (2T - 1) (T (ell h abs(R) + 2k) + 1) + n_"dead" <= q, $
then $abs(X) <= ell (m M + 2)$.

*Proof.* By adding $-a$ to the top residue we may assume $a = 0$. We may assume that $X$ is not empty, and fix $x^0 in X$. For an input wire $e in.not R$ write $nu_e (z)$ for its value on $omega(x,z)$, which by (2) does not depend on $x$.

_A popular fibre._ Let $beta$ be the set of bottom gates entered by at least one wire of $R$, so $abs(beta) <= abs(R)$. For $g in beta$ and a party $l$ let $F_(g,l) (z)$ be the sum of $nu_e (z)$ over the input wires $e in.not R$ that enter $g$ and have $l(e) = l$. By (2), $F_(g,l)$ does not depend on $z_l$. The map $z |-> (F_(g,l) (z))_(g in beta, l <= h)$ takes at most $m^(h abs(beta))$ values, so there is $z^*$ such that the set
$ E = {z : F_(g,l) (z) = F_(g,l) (z^*) "for all" g in beta, l <= h} $
has at least $2^(h k q) \/ m^(h abs(beta))$ elements. Moreover $E = inter.big_l E_l$, where $E_l$ is defined by the equations with index $l$ and does not depend on $z_l$. The set $E$ is chosen without reference to any row.

_All labels on the fibre._ Let $Delta = m^(h abs(beta))$ and $A = q - n_"dead"$. Then $(Delta 3^k)^T <= 2^(T (ell h abs(R) + 2k)) =: 2^sigma$, as $m <= 2^ell$ and $3 <= 4$. For every integer $N >= 1$ we have $(N+1)^N >= 2 N^N$. With $N = 2T - 1$ and $A >= N (sigma + 1)$, which is the hypothesis, this gives
$ (2T)^A = (N+1)^A >= 2^(sigma + 1) N^A > (Delta 3^k)^T (2T-1)^A. $
By Lemma 11 every element of $bb(F)_3^k$ is the label of some $z in E$. For every $y in X$ choose $z^y in E$ with $Y(z^y) = tau(y)$.

_Splitting the residues._ Let $z in E$. For $g in beta$ the residue of $g$ on $omega(x,z)$ is the sum of the values of its wires in $R$, which by (1) depend only on $x$, and of $sum_l F_(g,l) (z) = sum_l F_(g,l) (z^*)$. So it is a function of $x$ alone. A bottom gate outside $beta$ has only wires outside $R$, so its residue is a function of $z$ alone. Consequently every wire entering a middle gate or the top gate from below, and every input wire, carries a function of $x$ alone or a function of $z$ alone. Therefore, for $z in E$, every middle gate $g$ has residue $alpha_g (x) + gamma_g (z)$, and the top residue is
$ theta(x) + eta(z) + sum_(e = 1)^M psi_e (alpha_(g(e)) (x) + gamma_(g(e)) (z)), $
where $e$ runs over the wires from middle gates to the top, $g(e)$ is the source of $e$ and $psi_e$ its function.

_The diagonal._ Let $D(x,y)$ be the top residue on $omega(x, z^y)$, for $x, y in X$. By (3), $D(x,y) != 0$ exactly when $x = y$. By the previous display,
$ D(x,y) = theta(x) dot 1 + 1 dot eta(z^y) + sum_(e=1)^M sum_(rho in ZZ_m) [alpha_(g(e)) (x) = rho] dot psi_e (rho + gamma_(g(e)) (z^y)), $
a sum of $m M + 2$ products. Lemma 12 gives $2^abs(X) <= m^(m M + 2) <= 2^(ell (m M + 2))$. $square$

*Local wires.* In the application the family $omega(x,z)$ is described position by position, as in \[1, Section 2\]. Every position of the input is of one of three kinds: a _constant_; a _row position_ in one of $rho$ _offsets_, which for a chosen offset $r < rho$ holds a function of $x$ if its offset is $r$ and a constant otherwise; or a _buffer position_ that holds a function of one bit $z_l (i,j)$.

*Lemma 14 (\[1, Lemma 8\]).* Let $d >= 1$, $h = d+1$, and let a circuit with $W'$ input wires, all $d$-local, be given together with such a description, in which all places are live. There are an offset $r$, a set of dead places and a set $R$ of input wires such that, when the buffer bits at dead places are set to $0$, conditions (1) and (2) of Theorem 13 hold, $rho abs(R) <= d W'$ and $n_"dead" <= d abs(R)$.

*Proof.* Each wire reads at most $d$ positions, so there are at most $d W'$ pairs of a wire and a row position read by it. Choose the offset $r$ for which the number of such pairs is smallest, and let $R$ be the set of wires that read a row position of offset $r$; then $rho abs(R) <= d W'$. Call a place $(i,j)$ dead if a wire of $R$ reads a buffer position holding a bit $z_l (i,j)$; there are at most $d abs(R)$ dead places. After the dead buffer bits are set to $0$, a wire of $R$ reads only constants and functions of $x$. A wire outside $R$ reads no row position of offset $r$, and the row positions of the other offsets hold constants; so it reads constants and at most $d$ buffer positions, which belong to at most $d$ of the $d+1$ parties. $square$

Setting the buffer bits at dead places to $0$ replaces the label by the label with these dead places. No wire reads both a position that depends on the row and a position that depends on a live buffer bit; wires that would do so have had their buffer places switched off. Only the places on such wires are switched off, not all places read by the gates they enter.

= Proof of Theorem 2

We first prove a statement for a fixed length. Recall $P(b)$, $ell$, $Q$, $A$ and $K(m,d)$ from Section 1, and put
$ A_0 (d, b) = (2^(d+1) - 1)(2^(d+1) b 2^b + 1). $

*Theorem 15.* Let $m >= 2$, $d >= 1$, $b >= 1$ and $n$ be such that
$ n^2 <= 2^(b^2), quad P(b) dot Q dot 2 A_0 (d,b) <= n, quad 4 ell <= n^2. $
Let $f : S_4 -> {0,1}$ be not constant on some coset of $V$. Then every circuit of depth at most three over $ZZ_m$ with $d$-local input wires that computes $f(w_1 dots.c w_n)$ for all $w in S_4^n$ has at least $n^2 \/ (K(m,d) P(b)^2)$ wires.

*Proof.* Let the circuit have $W$ wires, of which $W'$ are input wires and $M$ go from middle gates to the top, and let its output be $nu xor [r_"top" != a]$. Let $h = d + 1$, $J = 2^b$, $k = b J$, and
$ H = floor(n \/ P(b)), quad q = floor(H \/ Q). $
By the second hypothesis $H >= 2 Q A_0$ and $q >= 2 A_0 >= 2$.

_The restricted word._ By Lemma 9 choose $l, s$ with $f(l s) = nu$ and $f(l v s) = 1 - nu$. The rows are $X = [J]^b$, the index set of the labels is $[k] = [b] times [J]$, and $tau(y)$ is the table of the row $y$. We turn the word $cal(W)(x, Y)$ of Section 3 into a word of length $n$ with $rho = H$ offsets and $q$ places per index as follows.

- A constant slot becomes one constant position.
- A row slot $T^([x_i = j])$ becomes $H$ consecutive row positions with the offsets $0, dots, H-1$. For the chosen offset $r$, the position with offset $r$ holds $T^([x_i = j])$ and the others hold the identity.
- A column slot $r^(c Y_(i j))$ becomes $q$ consecutive conjunction blocks $beta_h (c)$ of Lemma 6, the block number $t < q$ on the bits $z_1 ((i,j), t), dots, z_h ((i,j), t)$. These are $q Q <= H$ buffer positions, and their product is $r^(c Y(z)_(i j))$ with all places live. Every column slot for the index $(i,j)$ uses the same bits, whatever its multiplier $c$ and wherever it occurs.
- The remaining positions, up to length $n$, hold the identity.

The slots keep their order, so no letter is moved past another. The word needs at most $2 + 3^b (1 + 2b (1 + 4 J H)) <= P(b) H <= n$ positions. For every offset $r < H$, every row $x$ and all buffers $z$ its product is $cal(W)(x, Y(z))$. By (2), if $Y(z) = tau(y)$ the product is $l v s$ for $x = y$ and $l s$ for $x != y$, so the output is $1 - nu$ for $x = y$ and $nu$ otherwise. Hence the top residue differs from $a$ exactly when $x = y$: condition (3) of Theorem 13 holds for every offset, for either value of $nu$.

_First case: the engine applies._ Suppose that every integer $L$ with $H L <= d W'$ satisfies
$ (2^(d+1) - 1)(2^d (ell (d+1) L + 2k) + 1) + d L <= q. quad quad (3) $
Take $r$, $R$ and the dead places from Lemma 14, and $L = abs(R)$. Then $H L <= d W'$ and $n_"dead" <= d L$, so (3) gives the hypothesis of Theorem 13 for the masked family. The label of the masked buffers with all places live is the label with the dead places, so condition (3) holds as well. Theorem 13 gives $2^(b^2) = abs(X) <= ell (m M + 2)$. With $n^2 <= 2^(b^2)$ and $4 ell <= n^2$ we get $n^2 <= 2 ell m M <= K(m,d) P(b)^2 W$.

_Second case._ Otherwise there is $L$ with $H L <= d W'$ for which (3) fails. The left side of (3) is $A L + A_0$, so $q < A L + A_0 <= A L + q\/2$ and $q < 2 A L$. Hence $H q < 2 A H L <= 2 A d W'$. Since $H >= 1$ and $q >= 1$ we have $n < P(b)(H+1) <= 2 P(b) H$ and $H < Q (q+1) <= 2 Q q$, so
$ n^2 <= 4 P(b)^2 H^2 <= 8 P(b)^2 Q dot H q <= 16 Q A d dot P(b)^2 W' <= K(m,d) P(b)^2 W. quad square $

*Proof of Theorem 2.* Let $b = ceil(sqrt(2 log_2 n))$. Then $b^2 >= 2 log_2 n$, so $n^2 <= 2^(b^2)$. We have $P(b) <= 12 b 6^b <= 2^(4b+4)$, $Q <= 2^(d+2)$ and $2 A_0 (d,b) <= 2^(2d+4+2b)$, so the second hypothesis of Theorem 15 holds if $6b + 3d + 10 <= log_2 n$. As $b <= sqrt(2 log_2 n) + 1$, this and $4 ell <= n^2$ hold for all $n >= n_0 (m,d)$. For the asymptotic form, $log_2 P(b)^2 <= 2 b log_2 6 + 2 log_2 (12 b)$ and $b <= sqrt(2 log_2 n) + 1$. $square$

*Proof of Corollary 3.* Theorems 1 and 2 with $m = 6$, $d = 1$ and $f = B$. $square$

*Remarks on the proof.* (a) The fibre $E$ in Theorem 13 is chosen after the offset and the dead places, and it does not depend on the row. The representatives $z^y$ are chosen once for each column $y$ and are used for all rows.

(b) A column slot for the index $(i,j)$ occurs $4 dot 3^b$ times in the word, with the same bits each time. The label has $q$ independent blocks per index, not $q$ times the number of occurrences. The argument does not need more: Lemma 11 has to beat the factor $3^k$ with $k = b 2^b = 2^(O(sqrt(log n)))$, while $q = n^(1 - o(1))$. A wire still reads at most $d$ buffer positions, hence at most $d$ bits, however often a bit is repeated.

(c) The identity (1) is used for arbitrary tables only to define the family. The tables $tau(y)$ are selected after the fibre has been fixed; the buffers are never conditioned on being a table of a row.

(d) _Effective range._ The bound is asymptotic. For $m = 6$ and $d = 1$, evaluating the hypotheses of Theorem 15 with $b = ceil(sqrt(2 log_2 n))$ at powers of two, they hold at $n = 2^k$ exactly for $k >= 56$, and the bound $n^2 \/ (2404 P(b)^2)$ exceeds $n$ at $n = 2^k$ exactly for $k = 98$ and $k >= 103$; it does not for $99 <= k <= 102$, because $b$ grows from $14$ to $15$ at $k = 99$. For $d = 2$ the hypotheses hold exactly for $k = 60$ and $k >= 64$, and the bound exceeds $n$ exactly for $108 <= k <= 112$ and $k >= 114$. For $d = 3$ the hypotheses hold exactly for $k >= 67$, and the bound exceeds $n$ exactly for $k = 112$ and $k >= 118$. Here $K(6,2) = 81316$ and $K(6,3) = 1523844$ replace $2404$, and these statements are checked in Lean. No computation with actual circuits can reach this range.

= Functions that are constant on the cosets of $V$

*Proof of Proposition 4.* By Lemma 5 the map $gamma_(u,c,s) |-> (c,s)$ is a homomorphism of $S_4$ onto the group of the six maps $z |-> x + (-1)^t z$ of $bb(F)_3$, for $x in bb(F)_3$ and $t in ZZ_2$, with kernel $V$: the composition of $(x,t)$ and $(x',t')$ is $(x + (-1)^t x', t + t')$. A function $f$ that is constant on the cosets of $V$ is $f = f' compose$ this homomorphism, and an input wire may carry any function of a letter. So it suffices to compute $f'(r, Theta)$, where $(r, Theta)$ is the product of $n$ letters $(x_j, t_j)$:
$ Theta = sum_j t_j in ZZ_2, quad r = sum_j (-1)^(sum_(i < j) t_i) x_j in bb(F)_3. $
Let $beta = ceil(sqrt(n))$. Split the positions into $sigma = ceil(n \/ beta) <= beta$ consecutive blocks of length at most $beta$. For a position $j$ let $v_j in ZZ_2$ be the sum of the $t_i$ over the earlier positions $i$ of its block, and for a block $i$ let $theta_i in ZZ_2$ be the sum of the $t_j$ over all positions before the block. Then
$ r = sum_(i) (-1)^(theta_i) R_i, quad R_i = sum_(j "in block" i) (-1)^(v_j) x_j. $
Again $ZZ_6 = ZZ_2 times ZZ_3$, and the residue $3 p + 4 x$ determines $p in ZZ_2$ and $x in ZZ_3$.

_Bottom gates._ For each position $j$ a gate with residue $3 v_j + 4 x_j$, by one wire from $j$ and one from each earlier position of its block. For each block $i$ a gate with residue $3 theta_i$, and one gate with residue $3 Theta$. These are at most $n beta + n sigma + n$ input wires.

_The polynomial._ For fixed $Theta$ the function $r |-> f'(r, Theta)$ on $bb(F)_3$ is a polynomial $alpha_0 (Theta) + alpha_1 (Theta) r + alpha_2 (Theta) r^2$, and $alpha_e (Theta) = beta_e + gamma_e (-1)^Theta$ with $beta_e, gamma_e in bb(F)_3$, since $2$ is invertible. Expanding $r$ and $r^2$ and using $R_i R_(i') = 2 ((R_i + R_(i'))^2 - R_i^2 - R_(i')^2)$ in $bb(F)_3$, we obtain $f'(r, Theta)$ as a sum in $bb(F)_3$ of terms
$ kappa dot (-1)^(epsilon Theta + sum_(i in I) theta_i) dot Lambda^e, $
with a constant $kappa in bb(F)_3$, $epsilon in {0,1}$, $e in {0,1,2}$, a list $I$ of at most two blocks, and $Lambda$ a sum of at most two of the $R_i$ with $i in I$ (possibly the same one twice). The sign of a product $R_i R_(i')$ is kept on each of the three squares, also on the square that no longer contains one of the two blocks. There are $2$ terms with $e = 0$, $2 sigma$ with $e = 1$ and $6 sigma^2$ with $e = 2$.

_Middle gates._ One gate per term. It receives from the gate of each position $j$ of the blocks of $Lambda$ a wire carrying $4 (-1)^(v_j) x_j$ (two such wires if the block occurs twice in $Lambda$), from the gate of each block $i in I$ a wire carrying $3 theta_i$, and if $epsilon = 1$ a wire carrying $3 Theta$. Its residue is $3 (epsilon Theta + sum_(i in I) theta_i) + 4 Lambda$, by at most $2 beta + 3$ wires.

_Top gate._ From the middle gate of a term with residue $3 p + 4 Lambda$ it receives one wire carrying $4 mu$, where $mu in {0,1,2}$ represents $kappa (-1)^p Lambda^e in bb(F)_3$. The map $mu |-> 4 mu$ is an injective homomorphism of the additive group of $bb(F)_3$ into $ZZ_6$, so the top residue is $4 f'(r, Theta)$, which is nonzero exactly when $f' = 1$.

The number of wires is at most $n beta + n sigma + n + (2 + 2 sigma + 6 sigma^2)(2 beta + 4)$. $square$

The circuit computes all $64$ functions on $S_3$; no property of $f'$ is used. The construction is that of the project's source for this proposition, which treats more generally semidirect products of an abelian $p$-group by an abelian group of coprime order; we have not checked that generalization and do not use it.

= Limits and open problems

*Prime powers.* Theorem 2 is stated for all $m >= 2$, but for prime powers it is vacuous for large $n$, as in \[1, Section 7\].

*Proposition 16.* Let $m = p^e$ be a prime power and $d >= 1$. There is $n_1 = n_1 (m,d)$ such that for $n >= n_1$ no circuit of depth at most three over $ZZ_m$ with $d$-local input wires computes $f(w_1 dots.c w_n)$ on $S_4^n$, for any $f : S_4 -> {0,1}$ that is not constant on some coset of $V$.

*Proof.* Consider inputs given by bits $y_1, dots, y_b$ such that every position holds a letter depending on at most one bit. The argument in the proof of \[1, Proposition 18\] shows that on such inputs the output of a circuit of depth at most three over $ZZ_(p^e)$ with $d$-local input wires is a polynomial over $bb(F)_p$ in the bits of degree at most $Delta^* = kappa^3 d$, where $kappa = e^2 (p-1)^2 p^(e-1)$. Take $l, s$ from Lemma 9 for $nu = 0$ and the word
$ l dot product_(a in bb(F)_3^b) (R_a v R_a^(-1)) dot s, quad R_a = product_(i <= b) r^(a_i) r^(-a_i y_i), $
in which $R_a^(-1)$ is written as $product_i r^(-a_i) r^(a_i y_i)$. Every letter depends on at most one bit, and $R_a = r^(a dot z)$ with $z_i = 1 - y_i$. By Lemma 8 the product is $l v s$ if all $y_i = 1$ and $l s$ otherwise. So the output is the conjunction of $b$ bits, whose unique multilinear representation over $bb(F)_p$ has degree $b$. Therefore $b <= Delta^*$, which fails for $b = Delta^* + 1$ once $n >= 2 + 3^b (4b + 1)$. $square$

So the content of Theorem 2 lies in moduli with at least two distinct prime factors. For $m = 6$ it is not vacuous, by Theorem 1.

*The output gate.* Theorem 13 needs the top residue to differ from one value exactly on the diagonal. As in \[1, Section 7\], we do not know how to treat an output gate with an arbitrary accepting set.

*Larger tables.* The constants of Theorem 2 depend on $d$ through $Q$ and $A$, which are exponential in $d$, and through $n_0$. The proof gives nothing when $d$ grows with $n$ fast enough that a wire can read a whole conjunction block.

*Problem 1.* Is the depth-three wire complexity of $B(w_1 dots.c w_n)$ over $ZZ_6$ of order $n^2$? The loss $P(b)^2$ comes from the $3^b$ conjugates in Lemma 8.

A sketch from the same source claims the bound $n^2 \/ 2^(O((log n)^(1\/3)))$ for the identity predicate of the group $bb(F)_3^3 times.r S_4$ of order $648$, where $S_4$ permutes the coordinates of the vectors of $bb(F)_3^4$ with coordinate sum zero; no polynomial upper bound at depth three is claimed there. We have not verified that sketch, and it is not used here.

*Problem 2.* Determine the depth-three wire complexity over $ZZ_6$ of the properties of a product in $S_3$. Proposition 4 gives $O(n^(3\/2))$. Is there a metabelian group, a fixed modulus and a property of the product with polynomial size and $n^(1+epsilon)$ wires at depth three?

*Problem 3.* Does $B(w_1 dots.c w_n)$ require $n^(1+epsilon)$ wires in circuits of four layers of $MOD_6$ gates?

*Problem 4.* For which finite solvable groups $G$ and which properties does the bound $n^(2-o(1))$ of Theorem 2 hold at depth three? The proof uses a subgroup isomorphic to $S_3$ acting on a normal subgroup isomorphic to $V$; we have not examined other groups of derived length three, such as $"SL"(2,3)$.

= Lean formalization

The Lean 4 development, built on Mathlib, checks Theorems 1, 2, 13 and 15, Corollary 3, Proposition 4, Lemmas 5 to 12 and 14 and the numbers of Remark (d), with the differences listed below. Each headline depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

*Formal statements.* All names are in the namespace `DepthThree`.

#table(
  columns: (auto, auto, auto),
  stroke: 0.4pt,
  inset: 5pt,
  [*Statement*], [*Lean theorem*], [*File*],
  [Theorem 1, as stated (gate counts, exactly $n^2 + 3n$ wires)], [`piBit_upper_exact`], [`PaperForm.lean`],
  [Theorem 1, upper bound only], [`piBit_upper`], [`OneS4Upper.lean`],
  [Theorem 2, the bound $n^2 \/ (K(m,d) P(b)^2)$ with $b = ceil(sqrt(2 log_2 n))$], [`lower_exact`], [`PaperForm.lean`],
  [Theorem 2, the form $c n^2 \/ 2^(C sqrt(log_2 n))$ for every $C > 2 sqrt(2) log_2 6$], [`lower_sharp`], [`PaperForm.lean`],
  [The same for $B$, $m = 6$, $d = 1$ (with Theorem 1: Corollary 3)], [`piBit_lower_sharp`], [`PaperForm.lean`],
  [Theorem 2 with exponent $16 sqrt(log_2 n)$ (weaker, also $d = 0$)], [`lower_general`, `piBit_lower`], [`Headline.lean`],
  [$P(b) <= 12 b dot 6^b$; $K(6,1) = 2404$], [`Pslots_le_six`, `Kconst_six_one`], [`PaperForm.lean`],
  [Proposition 4 ($beta = ceil(sqrt(n))$, the stated wire count)], [`prop4_ceil`], [`S3Circuit.lean`],
  [Proposition 4 for any $beta$ with $n <= beta^2$; the bound $250 n sqrt(n)$], [`prop4`, `prop4_three_halves`], [`S3Circuit.lean`],
  [Lemma 5], [`gam_bijective`, `gam_mul`, `gam_translations`, `gam_rr`, `gam_TT`, `gam_vv`, `rr_eq`, `TT_sq`, `TT_rot_TT`, `piBit_eq_fpi`], [`Field4.lean`],
  [Remark (d), $d = 1, 2, 3$; $K(6,2)$, $K(6,3)$], [`remark_d_one`, `remark_d_two`, `remark_d_three`, `Kconst_six_two`, `Kconst_six_three`], [`Range.lean`],
  [Theorem 15], [`wires_lower`], [`Headline.lean`],
  [Theorem 15, the first case of the proof], [`core`], [`Lower.lean`],
  [Lemmas 6 and 7], [`and_step`, `ev_andBlock`, `gate_step`, `ev_gate`], [`S4Word.lean`, `TWord.lean`],
  [Lemma 8], [`sum_tK`, `prod_kv`], [`S4Word.lean`],
  [Lemma 9], [`orient`], [`S4Word.lean`],
  [The word of Section 3 and its layout, (1), (2)], [`ev_prog`, `length_prog`, `diag_oneHot`], [`TWord.lean`, `Lower.lean`],
  [Lemma 10], [`phase_bound`], [`Phase.lean`],
  [Lemma 11], [`tcylinder_full`], [`Phase.lean`],
  [Lemma 12], [`diagonal_bound`], [`Rectangle.lean`],
  [Theorem 13], [`tengine`], [`TEngine.lean`],
  [Lemma 14 with Theorem 13], [`tlocal_core`], [`TRestrict.lean`],
)

*Models.* `Model.lean` and `Local.lean` are copied from the companion project. `GCircuit m Ω` is a circuit of depth at most three over `ZMod m` whose input wires carry functions `Ω → ZMod m`; `Local d` says that each of these functions depends on at most `d` positions when `Ω` is a type of words; the output is `[top residue + offset ≠ 0]`, optionally negated, and `wires` is the number of wires. `S4` is `Equiv.Perm (Fin 4)`, and `piBit g` is `decide ((g 0).val % 2 = 1)`, which is $B$. A circuit computes $f$ of the product when `Γ.out w = f (List.ofFn w).prod` for all `w`. The hypothesis on $f$ is stated as `k₀ ∈ V4` and `f g ≠ f (g * k₀)` for some `g`, `k₀`, where `V4` is the explicit set of the four elements of $V$.

The statement of `piBit_upper_exact` is: for every $n$ there is `Γ : GCircuit 6 (Fin n → S4)` with `Γ.Local 1`, `Γ.nB = n`, `Γ.nM = n`, `Γ.offset = 0`, `Γ.negate = false`, `Γ.out w = piBit (List.ofFn w).prod` for all `w`, and `Γ.wires = n ^ 2 + 3 * n`. The statement of `lower_exact` is: for $m >= 2$ and all $d$, for all $n >= n_0 = 2^((6d+40)^2) + 4 ell$, every $f$ with `k₀ ∈ V4` and `f g ≠ f (g * k₀)` for some `g`, `k₀`, and every `Γ : GCircuit m (Fin n → S4)` with `Γ.Local d` that computes $f$ of the product satisfies $n^2 <= K(m,d) P(b)^2 dot$ `Γ.wires` with $b = ceil(sqrt(2 log_2 n))$ (`bPaper n`). The statement of `lower_sharp` is: for $m >= 2$, all $d$ and every real $C > 2 sqrt(2) log_2 6$ there are a real $c > 0$ and $n_0$ such that for all $n >= n_0$ and all such $f$ and `Γ` we have $c n^2 \/ 2^(C sqrt(log_2 n)) <= $ `Γ.wires`; here $c = 1 \/ (K(m,d) M_C)$ with $M_C$ depending only on $C$, so $C$ is absolute. The statement of `prop4_ceil` is: for every `f : S4 → Bool` with `f (g * k) = f g` for all `g` and all `k ∈ V4`, and every $n$, there is `Γ : GCircuit 6 (Fin n → S4)` with `Γ.Local 1`, `Γ.offset = 0`, `Γ.negate = false`, `Γ.out w = f (List.ofFn w).prod` for all `w`, and at most $2 n beta + n + (6 beta^2 + 2 beta + 2)(2 beta + 4)$ wires, $beta = ceil(sqrt(n))$. In `Range.lean`, `Hyp d k b` is the conjunction of the three hypotheses of Theorem 15 (as in `wires_lower`) for $m = 6$ and $n = 2^k$, `Exceeds d k b` says $n dot K(6,d) P(b)^2 < n^2$, and `remark_d_one` states, for $k >= 1$ and $b = ceil(sqrt(2k))$, that `Hyp 1 k b` holds iff $k >= 56$ and `Exceeds 1 k b` holds iff $k = 98$ or $k >= 103$; `remark_d_two` and `remark_d_three` are the cases $d = 2, 3$ of Remark (d).

*Differences from the text.* The group elements are permutations of `Fin 4`, and the identities of Lemmas 6 to 9 are checked by evaluation over the finite group. For Lemma 5, `Field4.lean` gives $bb(F)_4$ by explicit tables on `Fin 4`, defines `gam (u, c, s)` and checks the assertions of Lemma 5 by kernel evaluation; the proof of Theorem 1 does not use it. The proof of Lemma 8 in Lean uses the group $ZZ_2^2$ of translations and the same substitution $a |-> a + epsilon$. In `Phase.lean` the character is Mathlib's standard additive character of `ZMod 3`. The formal proof of Theorem 1 uses the circuit of Section 2. In `lower_general` the parameter is $b = floor(sqrt(2 ceil(log_2 n))) + 1$, which is at least $ceil(sqrt(2 log_2 n))$ and at most $sqrt(2 log_2 n + 2) + 1$; the bound is stated with the exponent $16 sqrt(log_2 n)$ and the constant $c = 1 \/ (2^(16) K(m,d))$, not with the constant $7.31...$ of Theorem 2; and the threshold is $n_0 = 2^((6d+40)^2) + 4 ell$, which is far from the effective range of Remark (d). The bound of Theorem 2 with $P(b)$ is `wires_lower`, which has $b$ as a free parameter and the three hypotheses of Theorem 15. The statement `lower_general` also covers $d = 0$. The statements `lower_exact` and `lower_sharp` use the parameter $b = ceil(sqrt(2 log_2 n))$ of Theorem 2 and have the same threshold $n_0 = 2^((6d+40)^2) + 4 ell$. In the formal proof of Proposition 4 the image of a letter in $S_3$ is given directly by two maps `qt`, `qx` on `S4` whose homomorphism property and kernel $V$ are checked by evaluation; the positions are split into $beta$ blocks $floor(j \/ beta)$, some possibly empty, so the count has $beta$ in place of $sigma$, which is the bound as stated in Proposition 4.

*Scope.* Proposition 16, which uses the degree argument of \[1, Proposition 18\], and the facts about groups of order at most $24$ quoted in Section 1 are not part of the formalization. The script `Check.py` checks Proposition 4 and Lemma 5 by computation for small cases independently of Lean.

= References

\[1\] _Three layers of composite modular gates need nearly quadratic wires for the word problem of $A_5$._ Companion paper in the same repository, #link("https://github.com/dberlin/random-agent-research/tree/main/depth-three-wires")[`depth-three-wires/Paper.pdf`], 20 December 2026. \
\[2\] A. Chattopadhyay, N. Goyal, P. Pudlák and D. Thérien. #link("https://doi.org/10.1109/FOCS.2006.46")[_Lower bounds for circuits with $MOD_m$ gates._] FOCS, 2006, pp. 709–718. \
\[3\] D. A. M. Barrington and D. Thérien. #link("https://doi.org/10.1145/48014.63138")[_Finite monoids and the fine structure of $"NC"^1$._] Journal of the ACM 35(4), 1988, pp. 941–952. \
\[4\] L. Babai, N. Nisan and M. Szegedy. _Multiparty protocols, pseudorandom generators for logspace, and time-space trade-offs._ Journal of Computer and System Sciences 45(2), 1992, pp. 204–232.
