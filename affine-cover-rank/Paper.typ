#set document(title: "Fourier support versus rank for XOR tables on unions of affine pieces")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 1): it => { counter(math.equation).update(0); it }
#set math.equation(supplement: none)
#set math.equation(numbering: n => { let h = counter(heading).get().first(); "(" + str(h) + "." + str(n) + ")" })

#let sp = math.op("sp")
#let rk = math.op("rank")
#let codim = math.op("codim")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Fourier support versus rank for XOR tables \ on unions of affine pieces]

22 December 2026]

*Abstract.* Let $f : bb(F)_2^n -> bb(R)$ be nonzero with Walsh support of size $k$, let $X subset.eq bb(F)_2^n$ be a union of $s$ affine subspaces (the row pieces), let $Y subset.eq bb(F)_2^n$ be arbitrary, and let $r$ be the real rank of the restricted XOR table $(f(x+y))_(x in X, y in Y)$. Assume a fixed representation floor: every $z$ has at least $delta 2^n$ representations $z = x + y$ with $x in X$, $y in Y$, for a constant $0 < delta <= 1$. We prove $log k <= M_delta log^2(2s) log(2 s r)$ with an explicit $M_delta$; $log k <= O_delta ((1+c)^2 (1 + c + log r))$, independently of $s$, when every piece has codimension at most $c$; $log k <= 81 delta^(-1) log(2r\/delta) log(2 + B max(1, s\/log(2r\/delta)))$ when the pieces are coordinate subcubes covering each point at most $B$ times; $log(2k) <= F_delta log^2(2 + s\/log(2k)) log(2 s r)$ for arbitrary affine pieces, which gives $k <= (2 + r)^(O(1))$ whenever $s = O(log k)$; and $log k <= 2^(18) delta^(-1) w (8 w + log r)$ with $w = ceil(log(8 s\/delta))$, a single logarithm of $s$, which gives $log(2 + r) = Omega(L\/log(2L))$ with $L = log(2k)$ whenever $s$ is polynomial in $L$. Consequently, for sign tables with $log k >= alpha n$ and $s = O(n)$, the trivial protocol of $n + 1$ bits is within a constant factor of $log r$, so deterministic communication equals $Theta(log(2 + r))$ on such tables; with polynomially many pieces it is $O(log(2 + r) log log(4 + r))$. The proofs combine a fiber-rank bound, an interpolation identity with signed corrections, a weighted power bound for covers by parity tests, an entropy-deficit argument for counting bad offsets, affine retractions, and, for the single-logarithm bound, auxiliary tests that keep one list of frequencies on all accepting fibers, combined through an uncertainty-principle completion of two success strips. These are rank-versus-sparsity comparisons for a restricted class of tables; they say nothing about the general log-rank conjecture, and the high-support hypothesis excludes, for instance, the iterated Sort functions. The Walsh-analytic identities, the fiber and character-submatrix rank bounds, the first-hit count, the divergence and retraction lemmas, the Sort spectrum, the uncertainty inequality and the completion lemma of the list argument, and the final arithmetic of Theorems 1–6 are formalized in Lean 4 with Mathlib;#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/affine-cover-rank")] the probabilistic and combinatorial constructions that assemble them are not.

= Results

Throughout, $G = bb(F)_2^n$, $N = 2^n$, logarithms are to base two unless written $ln$, and all bounds hold for every $n >= 1$ to which the hypotheses apply. Section 3 states every definition in full; briefly: $f : G -> bb(R)$ is a nonzero _label_, its Walsh support $S$ has $k = sp(f) = |S|$ elements, $X = union.big_(i=1)^s C_i$ is a union of $s >= 1$ affine subspaces $C_i = x_i + H_i$ (the _pieces_, in arbitrary directions, possibly overlapping or repeated), $Y subset.eq G$ is arbitrary, $r$ is the rank over $bb(R)$ of the matrix $(f(x+y))_(x in X, y in Y)$, and the _floor_ hypothesis is
$ |X inter (z + Y)| >= delta N quad "for every" z in G, $ <floor>
for a fixed $0 < delta <= 1$. Then $r >= 1$. The number $r$ is the rank of a submatrix of the full XOR matrix $(f(x+y))_(x,y in G)$, whose rank is exactly $k$; the question is how much rank survives the restriction to $X times Y$.

Put $d = log(1\/delta)$ and
$ A_delta = (18 + 5 d) dot 24 ln(4\/delta) \/ delta, quad U_delta = A_delta (3 + d)^2, quad M_delta = 2 U_delta (5 + log U_delta). $

*Theorem 1.* Under @floor, $log k <= M_delta log^2(2 s) log(2 s r)$.

*Theorem 2.* If moreover every piece has codimension at most $c$, then, independently of $s$,
$ log k <= M_(delta\/2) (8 + 3 d)^3 (1 + c)^2 (1 + c + log r). $

*Corollary 1.* Let $alpha > 0$, $H >= 1$, and consider sign labels $f : G -> {-1, 1}$ satisfying @floor with $log k >= alpha n$ and either $log(2 s) <= H log(2 + n)$ or $1 + c <= H log(2 + n)$. Then $n <= C u^2 (u + v)$ with $u = log(2 + n)$, $v = log(2 + r)$ and $C$ depending only on $alpha, H, delta$; hence $n = O(log(2 + r) (log log(4 + r))^2)$, and the deterministic communication complexity of $(x, y) |-> f(x + y)$ on $X times Y$ is $O(log(2+r) (log log(4 + r))^2)$.

*Theorem 3.* Suppose all pieces are coordinate subcubes in one common basis of $G$ (each fixes a set of coordinates), every point of $G$ lies in at most $B$ pieces, and @floor holds. With $R = log(2 r\/delta)$,
$ log k <= 81 delta^(-1) R log(2 + B max(1, s\/R)). $
If in addition $s <= H log k$ for some $H > 0$, then $log k <= 2 A (P + log A + 2) R$ with $A = 81\/delta$ and $P = log(2 + B max(1, H))$, so $k$ is polynomial in $r$ for fixed $B, delta, H$.

For the strongest form put $L = log(2k) >= 1$, $ell_delta = log(1\/delta)$, $gamma = delta\/2$ and
$ d_0 = 4 + ell_delta, quad c_0 = 3 d_0 + 7 + 2 ell_delta, quad D_delta = 10240 (1 + ell_delta) \/ delta^2, quad B_delta = 2^(18) (1 + log D_delta) + 1, $
$ H_delta = (24 ln(2\/gamma)) / gamma (c_0 + 2 B_delta + 14 + log(1\/gamma)), quad F_delta = max{8, d_0, (338 H_delta)^4, 2 H_delta B_delta^2, H_delta B_delta^2 (1 + 338 B_delta)}. $

*Theorem 4.* Under @floor, for arbitrary affine pieces,
$ L <= F_delta log^2(2 + s\/L) log(2 s r), quad L = log(2 k). $

*Corollary 2.* (a) If $s <= C L$ for some $C > 0$, then with $C' = max(1, C)$ and $T = F_delta log^2(2 + C)$,
$ log(2 k) <= (2 T (2 + log C') + 36 T^2) log(2 + r), $
so $k <= (2 + r)^(D)$ with $D$ depending only on $C$ and $delta$.

(b) Let $alpha, C_1 > 0$. For sign labels satisfying @floor with $log k >= alpha n$ and $s <= C_1 n$, part (a) with $C = C_1\/alpha$ gives $n <= (D\/alpha) log(2 + r)$. The trivial protocol (the row player sends $x$, the column player answers $f(x+y)$) uses $n + 1$ bits. Every deterministic protocol uses at least $log r$ bits (Section 3.3), and at least one bit, since $log k >= alpha n > 0$ gives $k >= 2$, so $f$ is nonconstant and, every sum being represented, the table takes both values; hence it uses at least $max(1, log r) >= log(2 + r)\/(1 + log 3)$ bits. So the deterministic communication complexity of these restricted XOR tables is $Theta(log(2 + r))$, with constants depending only on $alpha, C_1, delta$.

(c) In particular, if $f$ has full Walsh support ($k = N$) and $s <= C n$, then $log(2 + r) >= n\/D'$ for a constant $D'$ depending only on $C, delta$: no such family has rank $2^(o(n))$.

Theorem 4 implies Theorem 1 up to constants (as $log(2 + s\/L) <= 2 log(2s)$), and it is stronger when $s$ is comparable to $log k$: Theorem 1 then loses a factor $log^2 log k$ that Theorem 4 does not. We keep Theorem 1 because its proof is shorter, its constant is much smaller ($M_1 approx 1.9 dot 10^5$ against $F_1 approx 8 dot 10^(44)$), and Theorem 2 is derived from it. Theorem 3 needs no bound on $s$ in terms of $k$ but only bounded overlap. Corollary 1 needs the strong hypothesis $log(2s) = O(log n)$ or bounded codimension $O(log n)$; Corollary 2 allows $s$ linear in $n$ and gives the optimal $Theta(log r)$.

The next two results replace the squared logarithm of Theorem 4 by a single logarithm of $s$. The first is a general statement about covers by parity tests (Section 3.1); write $K = sp(h)$ as in Theorem 7 below.

*Theorem 5 (list bound).* Let $h : bb(F)_2^m -> bb(R)$ be nonzero with $K = sp(h)$, and let $V_1, dots, V_v$ be parity tests of width at most $w >= 1$ with gap $gamma in (0, 1]$ under a distribution $mu$, such that $sp(h V_i) <= M$ whenever $mu_i > 0$, where $M >= 1$. Put $P = 10 + log(M\/gamma) + w$. Then
$ log K < 1024 w ceil(64 P\/gamma) <= 2^(17) (w\/gamma) P. $ <listbound>
If $h$ is nowhere zero, the same holds with $P = 10 + log(M\/gamma)$.

*Theorem 6.* Under @floor, for arbitrary affine pieces, with $w_0 = ceil(log(8 s\/delta))$,
$ log k <= 2^(18) (w_0 \/ delta) (8 w_0 + log r). $ <onelog>
Consequently, if $s <= C L^B$ with $L = log(2k)$, $C > 0$ and $B >= 0$, then
$ log(2 + r) >= L / (D_* log(2 L)), quad D_* = 5700 Q^2, quad Q = 2^(21) E^2 \/ delta, quad E = 1 + B + |log(8 C\/delta)|. $

*Corollary 3.* Let $alpha > 0$ and consider sign labels $f : G -> {-1, 1}$ satisfying @floor with $log k >= alpha n$ and either $s <= C n^B$ for constants $C > 0$, $B >= 0$, or every piece of codimension at most $c$ with $1 + c <= H log(2 + n)$. Then $n <= C_* log(2 + r) log log(4 + r)$ with $C_*$ depending only on $alpha, delta$ and $B, C$ (respectively $H$), and the deterministic communication complexity of $(x, y) |-> f(x + y)$ on $X times Y$ is $O(log(2 + r) log log(4 + r))$; it is at least $max(1, log r)$. Since $log(2 s) <= H log(2 + n)$ gives $s <= (2 + n)^H <= 3^H n^H$, this replaces the factor $(log log(4 + r))^2$ of Corollary 1 by $log log(4 + r)$ under each of its two hypotheses.

Compared with the weighted power bound (Theorem 7), whose exponent $eta$ is of order $gamma\/(w^2 log(2\/gamma))$ and whose bound carries the number $q$ of tests and the term $log m_h$, Theorem 5 improves the dependence on $w$ from quadratic to linear and removes $q$ and $log m_h$; its absolute constant is larger. Theorem 6 improves Theorem 1 asymptotically by a factor $log(2s)$: with $d = log(1\/delta)$ we have $w_0 <= 4 + log s + d <= (4 + d) log(2s)$ and $8 w_0 + log r <= 8 (4 + d) log(2 s r)$, so @onelog gives $log k <= 2^(21) (4 + d)^2 delta^(-1) log(2s) log(2 s r)$. Theorem 1 keeps the smaller absolute constant ($M_1 approx 1.9 dot 10^5$ against $2^(25) approx 3.4 dot 10^7$ at $delta = 1$), so at $delta = 1$ this form of Theorem 6 is the smaller bound only when $log(2s) > 2^(25)\/M_1 approx 180$. Compared with Theorem 4, Theorem 6 replaces the factor $log^2(2 + s\/L)$ by the single logarithm $w_0$. Theorem 6 is the stronger of the two when $log^2(2 + s\/L)$ exceeds a constant times $log(8 s\/delta)$, in particular for $s >= L^B$ with fixed $B > 1$, where Theorem 4 gives $log(2 + r) = Omega(L\/log^2(2L))$ and Theorem 6 gives $Omega(L\/log(2L))$. For $s <= L 2^(O(sqrt(log L)))$ (for example $s = O(L)$ or $s = L "polylog" L$), Theorem 4 remains stronger; for $s = O(L)$ it gives the polynomial bound $k <= (2 + r)^(O(1))$ of Corollary 2, which is unaffected, while Theorem 6 still loses a factor $log(2L)$. Accordingly, for polynomially many pieces Corollary 3 replaces the $(log log(4+r))^2$ of Corollary 1 by $log log(4+r)$, while for $s = O(n)$ Corollary 2(b) remains the stronger statement $Theta(log(2 + r))$. As for the floor, the constant $F_delta$ as stated grows like $delta^(-4)$ up to logarithms (through the branch $L < (338 H_delta)^4$), whereas @onelog depends on $delta$ only through the factor $delta^(-1)$ and through $w_0$.

= Scope

The theorems compare two quantities of one restricted table: the support $k$ of the label and the rank $r$ after restricting rows to $X$ and columns to $Y$. Several limitations should be kept in view.

_Not a log-rank result._ For the full XOR matrix ($X = Y = G$, one piece, $delta = 1$) the rank is exactly $k$ and every statement is trivial. The theorems are useful only when the restriction could a priori destroy rank, and they are about the rank of that restricted matrix. They do not bound communication in terms of rank for general XOR functions or general matrices. The communication statements of Corollaries 1 to 3 hold only for families with high support, $log k >= alpha n$, because the only protocol used is the trivial one; for low-support labels the theorems bound $log k$ but yield no protocol.

_The Sort control._ The iterated Sort functions are a standard example in which parity decision tree depth is superlinear in the logarithm of the Fourier sparsity (always $log k <= 2 dot$ depth, since a parity decision tree of depth $t$ has at most $2^t$ leaves, each an affine indicator of sparsity at most $2^t$). $"Sort"(x_1, x_2, x_3, x_4) = 1$ if and only if $x_1 >= x_2 >= x_3 >= x_4$ or $x_1 <= x_2 <= x_3 <= x_4$; the function is due to Ambainis \[12\] and was used by O'Donnell, Sun, Tan, Wright and Zhao \[1\]. Its $plus.minus 1$ version has Walsh expansion $(-chi_(12) - chi_(23) - chi_(34) + chi_(14))\/2$ (indices name the variables; signs for $x_i in {0,1}$ and $chi_T (x) = (-1)^(sum_(i in T) x_i)$), so its sparsity is $4$. The $d$-fold composition on $4^d$ bits has sparsity $4^(2^d - 1)$ \[1\], so $log k = 2(2^d - 1) < 2 sqrt(n)$; O'Donnell et al. show that its parity kill number, and hence its parity decision tree depth, is $(3^d + 1)\/2$ \[1\], which is $Theta((log k)^(log_2 3))$. Here $log k$ is far below $alpha n$: the high-support hypothesis of the communication corollaries excludes these functions, and our results say nothing new about them. Theorems 1 to 4 and 6 do apply to them as inequalities, but with $L = Theta(sqrt n)$ Theorem 4 gives only $r >= 2^(L\/(F_delta log^2(2 + s\/L)))\/(2s)$ on restricted tables, a bound polynomial in $2^(sqrt n)$ only when $s = O(L)$.

_Not a power bound for polynomially many pieces._ For $s$ polynomial in $L = log(2k)$, Theorem 6 gives $L = O(log(2+r) log log(4+r))$, that is $k <= (2 + r)^(O(log log(4 + r)))$, a quasi-polynomial bound. A polynomial bound $k <= (2 + r)^(O(1))$ is proved here only for $s = O(L)$ (Corollary 2); whether it holds for $s <= L^B$ with $B > 1$ we do not know. Likewise the communication bound of Corollary 3 is $O(log r log log r)$, not $Theta(log r)$.

_Parity decision trees._ A lower bound on parity decision tree complexity is not a lower bound on communication complexity, and an upper bound on communication via a parity decision tree requires the tree; we use neither.

_Known separations._ The known superlinear separations between deterministic communication and log-rank, starting with Göös, Pitassi and Watson \[9\], are not restricted XOR tables of the form considered here. Corollary 2(b) shows that within our class no such separation can exist: any family of restricted XOR sign tables with a fixed floor, $s = O(n)$ pieces and $log k >= alpha n$ has communication $Theta(log r)$, and with polynomially many pieces Corollary 3 bounds the gap by a factor $O(log log r)$.

_The floor must be fixed._ The constants grow as $delta -> 0$, and no bound uniform in $delta$ is possible: on complementary coordinate halves $X = bb(F)_2^(n\/2) times {0}$, $Y = {0} times bb(F)_2^(n\/2)$, a product $f(u, v) = g(u) g'(v)$ of two full-spectrum signs has restricted rank one and full Walsh support, but each sum has a single representation ($delta = 2^(-n)$). The inequalities remain true there only because their constants depend on $delta$.

_A negative companion statement is omitted._ We are aware of an argument that piece counts cannot in general be glued polynomially across a cover (an exponential loss), but we have not re-derived all of its steps and therefore omit it.

= Preliminaries

== Definitions

*Characters and Walsh support.* For $u, x in G$ let $u dot x = sum_i u_i x_i in bb(F)_2$ and $chi_u (x) = (-1)^(u dot x)$. The Walsh coefficient of $g : G -> bb(R)$ at $u$ is $hat(g)(u) = N^(-1) sum_x g(x) chi_u (x)$. The _Walsh support_ of $g$ is ${u : hat(g)(u) != 0}$ and its _sparsity_ $sp(g)$ is the size of the support (the zero frequency counts when present). For the label $f$ we write $S$ for its support and $k = sp(f)$.

*Affine pieces, codimension, owners.* An _affine piece_ is a coset $C = x_0 + H$ of a linear subspace $H subset.eq G$; its _codimension_ is $codim H = n - dim H$, and its _normal space_ is $K = H^perp = {u : u dot h = 0 "for all" h in H}$, of dimension $codim H$. A piece $C_i$ is an affine row piece of the table. Ordering the pieces, the _owner_ of $x in X$ is the first piece containing it; $A_i$ is the set of rows owned by $C_i$ and $a_i = |A_i|\/N$ its _owner mass_. Thus $sum_i a_i <= 1$ and $a_i <= |C_i|\/N = 2^(-codim H_i)$.

*Restricted XOR table, rank, floor.* The restricted XOR table of $f$ on $X times Y$ is the real matrix $(f(x + y))_(x in X, y in Y)$ and $r$ is its rank over $bb(R)$. A _representation_ of $z in G$ is a pair $(x, y) in X times Y$ with $x + y = z$; there are $|X inter (z + Y)|$ of them, and @floor requires at least $delta N$ for every $z$. The map $x |-> z + x$ is a bijection from the rows representing $z$ onto the columns representing $z$, so representations can be charged to rows (owners) or to columns. Since $f != 0$ and every $z$ is represented, some entry is nonzero and $r >= 1$.

*Overlap.* In Theorem 3, the pieces are _coordinate subcubes_: in a basis $e_1, dots, e_n$ common to all pieces, $C_i = {x : x_j = b_(i j) "for" j in J_i}$ for a set $J_i$ of fixed coordinates. The _overlap_ $B$ is the maximum over $x in G$ of the number of pieces containing $x$.

*Tests.* A _parity test of width $w$_ on $bb(F)_2^m$ is a function $V : bb(F)_2^m -> {0, 1}$ of the form $V(x) = phi(ell_1(x), dots, ell_w (x))$ with affine forms $ell_j$ and any $phi : bb(F)_2^w -> {0,1}$. Its _scope_ is the span of the linear parts of the $ell_j$. A test _fires_ at $x$ if $V(x) = 1$; its _density_ is $rho = Pr_x [V(x) = 1]$. A family of tests _covers_ if every point is fired by some test, and has _gap $gamma$_ under a probability distribution $mu$ on the indices if $sum_i mu_i V_i (x) >= gamma$ at every $x$. A test of width $w$ has sparsity at most $2^w$ (expand $phi$ in characters of its $w$ input bits).

*Communication model.* In a deterministic two-party protocol for $F : X times Y -> {0, 1}$, one player holds $x in X$, the other $y in Y$; they alternately send bits, each bit a function of the sender's input and the bits sent so far, until both know $F(x, y)$. The cost is the maximum number of bits sent; $D(F)$ is the minimum cost. We apply this to $F(x, y) = (1 - f(x+y))\/2$ for sign labels $f$.

== Elementary facts

*Lemma 1 (Walsh facts).* (a) The characters are orthogonal: $sum_x chi_u (x) = N [u = 0]$, and $sum_u hat(g)(u) chi_u (x) = g(x)$. (b) $sp(g + g') <= sp(g) + sp(g')$ and $sp(g g') <= sp(g) sp(g')$. (c) If $A : bb(F)_2^m -> G$ is affine, then $sp(g compose A) <= sp(g)$; invertible affine changes of coordinates preserve sparsity. (d) If $z + H$ is a coset of codimension $c$ and $t |-> g(z + t)$ has sparsity $sigma$ as a function on $H$ (_intrinsic sparsity_, in any linear coordinates of $H$), then $sp(g dot 1_(z + H)) <= 2^c sigma$. Consequently $sp(g) <= 2^(2c) max_z sigma_z$, the maximum over the cosets of $H$.

_Proof._ (a) A nontrivial character takes the value $-1$ somewhere, and translating by that point negates the sum; inversion follows. (b) Supports of sums lie in unions, and since $chi_u chi_v = chi_(u+v)$ supports of products lie in sumsets. (c) $chi_u (A x) = chi_u (b) chi_(A_0^T u)(x)$ for $A x = A_0 x + b$. (d) The global coefficient of $g 1_(z + H)$ at $u$ depends, up to a sign, only on the restriction of $u$ to $H$, which takes $2^c$ global values per intrinsic frequency. Summing over the $2^c$ cosets gives the consequence. $square$

*Lemma 2 (character submatrices).* For sets $S', T subset.eq G$ of frequencies and points, the matrix $(chi_u (v))_(u in S', v in T)$ has rank at least $|S'| |T| \/ N$.

_Proof._ $N^(-1\/2)(chi_u (v))_(u, v in G)$ is orthogonal, so the submatrix $Q$ divided by $sqrt(N)$ is a contraction: its singular values are at most one. Its squared Frobenius norm is $|S'||T|\/N$ and equals the sum of the squared singular values, of which at most $rk Q$ are nonzero. $square$

*Lemma 3 (triangular minors).* Let the columns of a matrix be partitioned into ordered blocks and each row assigned to a block such that the row vanishes on all earlier blocks. Then the rank is at least the sum over blocks of the ranks of the diagonal blocks (rows assigned to the block, columns of the block).

_Proof._ Choose a nonsingular square minor in each diagonal block; together they form a block triangular minor whose determinant is the product of theirs. $square$

*Absorption.* If $x >= 0$, $A >= 1$ and $x <= A(P + log(2 + x))$, then
$ x <= 2 A (P + log A + 2). $ <absorb>
Indeed $log(2 + y) <= 2 + y\/2$ for $y >= 0$ (as $2^(2 + y\/2) >= 4 + 2 y ln 2 >= 2 + y$), so $log(2 + x) <= log A + log(2 + x\/A) <= log A + 2 + x\/(2A)$; substitute and solve for $x$.

== Rank lower bounds communication

If a deterministic protocol for $F = (1 - f(x+y))\/2$ on $X times Y$ has cost $D$, its leaves partition $X times Y$ into at most $2^D$ rectangles on which $F$ is constant, so the sign matrix is a sum of at most $2^D$ matrices $plus.minus 1_(A times B)$ of rank one. Hence $D >= log r$ (compare Mehlhorn and Schmidt \[10\], Kushilevitz and Nisan \[11\]).

= The fiber bound and the weighted power bound

*Lemma 4 (fiber bound).* Let $H$ be a linear space, $g : H -> bb(R)$, and $T subset.eq H$ with $|T| = p |H|$. Then $p sp_H (g) <= rk (g(t + v))_(t in H, v in T)$. Consequently, if a piece $x_i + H$ is contained in $X$ and the columns $Y inter (b + H)$ have ambient mass at least $tau N$, then for $z = x_i + b$ the function $f dot 1_(z + H)$ has sparsity at most $r\/tau$.

_Proof._ Multiply the matrix on the left by the invertible character matrix of $H$: row $u$ becomes $|H| hat(g)(u) chi_u (v)$. Deleting the rows with $hat(g)(u) = 0$ and rescaling the others does not increase rank and gives the character submatrix of Lemma 2 on $H$, whose rank is at least $sp(g) |T| \/ |H|$. For the consequence, rows $x_i + t$ and columns $b + v$ give entries $f(z + t + v)$, so the restricted table contains this matrix with $p >= 2^(codim H) tau$; Lemma 1(d) multiplies the intrinsic count by $2^(codim H)$. $square$

*Lemma 5 (interpolation with signed corrections).* Let $h : bb(F)_2^m -> bb(R)$. Let $I$ be a covering family of $q$ parity tests of width at most $w$, and let $V_(i_1), dots, V_(i_t)$ be tests of width at most $w$ (not necessarily in $I$), none identically one, whose scopes form a direct sum, with densities $rho_1, dots, rho_t$ and $S = sum_j rho_j$. Let $R$ be the maximum of $sp(h V)$ over all these tests. Then
$ sp(h) <= R q (1 + 2^(w + 1) t) 2^(m - S). $

_Proof._ Choose coordinates in which the scope of $V_(i_j)$ is spanned by the coordinates of a block $j$ of $d_j$ bits (a matched test that is identically zero has $rho_j = 0$ and is dropped from the matched list, so $d_j >= 1$), the blocks disjoint, with $m - sum_j d_j$ leftover bits. On block $j$ let $E_j subset.eq bb(F)_2^(d_j)$ be the set of answers on which $V_(i_j) = 0$; it is nonempty and $|E_j| = 2^(d_j) (1 - rho_j)$, since the answers of independent forms are uniformly distributed. The restrictions of the block characters to $E_j$ span all functions on $E_j$; choose a basis of such restrictions containing the constant, with frequency set $B_j$, $|B_j| = |E_j|$. Let $P_j$ send a function to the unique combination of the characters in $B_j$ that agrees with it on $E_j$, applied separately for every value of the other bits, and let $P = P_1 dots.c P_t$. Then $P$ is linear, $P 1 = 1$, and every output of $P$ has at most $2^(m - sum d_j) product_j |B_j| = 2^m product_j (1 - rho_j) <= 2^(m - S)$ frequencies, since $1 - x <= 2^(-x)$ on $[0, 1]$.

Let $a_i$ ($i in I$) indicate the inputs whose first firing test in $I$ is $V_i$, so that $sum_(i in I) V_i a_i = 1$. Applying $P$,
$ 1 = sum_(i in I) V_i P a_i + sum_(i in I) (P(V_i a_i) - V_i P a_i). $ <signed>
Expand $V_i = sum_xi hat(V)_i (xi) chi_xi$ with at most $2^w$ terms and factor $chi_xi = product_j chi_(xi_j)$ over the blocks (and the leftover bits). Writing $M_j$ for multiplication by $chi_(xi_j)$, the commutator $P M - M P$ telescopes into $t$ terms in which the operators of blocks before $j$ are $M_l P_l$, those after $j$ are $P_l M_l$, and block $j$ carries $P_j M_j - M_j P_j$. The last operator vanishes on $E_j$ (both terms there equal $chi_(xi_j)$ times the input), so the $j$-th term is supported on ${V_(i_j) = 1}$; on blocks $l != j$ its frequencies lie in $B_l$ or $xi_l + B_l$, so it has at most $2^m product_(l != j) (1 - rho_l) <= 2^(m - S + 1)$ frequencies. Multiply @signed by $h$; use $(h V_i)(P a_i)$ in the first sum, and for a term $D$ supported on ${V_(i_j) = 1}$ use $h D = (h V_(i_j)) D$. Lemma 1(b) gives $sp(h) <= q R 2^(m-S) + q 2^w t R 2^(m - S + 1)$. $square$

The signed corrections are necessary: on six bits with three blocks of two bits whose zero sets have $3, 3, 1$ elements, the first sum of @signed alone differs from $1$ on between $18$ and $33$ of the $64$ points in our checks, while the corrected identity is exact (`Check.py`).

*Lemma 6 (small subcovers).* If tests on $bb(F)_2^m$ have gap $gamma$ under $mu$, then some $ceil((m+1)\/gamma)$ of them cover.

_Proof._ For $ceil((m+1)\/gamma)$ independent samples from $mu$, a fixed point is uncovered with probability at most $(1 - gamma)^(ceil((m+1)\/gamma)) <= e^(-(m+1))$, and $2^m e^(-(m+1)) < 1$. $square$

*Theorem 7 (weighted power bound).* Let $h : bb(F)_2^(m') -> bb(R)$ be nonzero with $K = sp(h)$, put $m_h = ceil(log K) + 1$, and let $V_1, dots, V_v$ be parity tests of width at most $w >= 1$ with gap $gamma in (0, 1]$ under a fixed distribution $mu$. With $R = max_i sp(h V_i)$, $eta = gamma\/(12 w^2 ln(2\/gamma))$ and $q = min{v, ceil((m_h + 1)\/gamma)}$,
$ K^eta <= 8 q (1 + 2^(w+1) m_h) R. $

_Proof._ If $K = 1$, some point with $h != 0$ fires a test, so $R >= 1$. Let $K > 1$, $Lambda = log K$, $T = eta Lambda$. We run stages, each starting from a current table $h'$ on some $bb(F)_2^(m'')$ with sparsity $k_0$, obtained from $h$ by affine pullbacks; the tests and $mu$ are pulled back along, so the gap persists and every $sp(h' V_i) <= R$ by Lemma 1(c).

_Compression._ Let $m = ceil(log k_0) + 1 <= m_h$ and pull back along a uniformly random linear map $A : bb(F)_2^m -> bb(F)_2^(m'')$. Two distinct frequencies collide with probability $2^(-m)$, so the expected number of frequencies colliding with another is at most $k_0 (k_0 - 1) 2^(-m) < k_0\/2$. Fix $A$ with at least $k_0\/2$ isolated frequencies; they cannot cancel, so the new sparsity $k'$ satisfies $k' >= k_0\/2 >= 2^m\/8$. If some test is now identically one, $R >= k' >= k_0\/2$, and we stop (we show below $k_0 >= K^(1\/2)$, so $R >= K^(1\/2)\/2 >= K^eta\/8$ since $eta <= 1\/2$). Otherwise Lemma 6 gives a covering subfamily of size at most $q$ (or use all $v$ tests).

_Matching._ Let $F(x) = mu{i : rho_i >= x}$ for the current densities. The gap gives $integral_0^1 F = sum_i mu_i rho_i >= gamma$, hence $integral_(gamma\/2)^1 F >= gamma\/2$; since $integral_(gamma\/2)^1 d x\/x = ln(2\/gamma)$, some $theta in [gamma\/2, 1]$ has $theta F(theta) >= lambda := gamma\/(2 ln(2\/gamma))$. Take an inclusion-maximal family of tests of density at least $theta$ whose scopes form a direct sum; it is nonempty and has $t <= m$ members. If $S = sum rho_j >= T$, Lemma 5 gives $2^m\/8 <= k' <= R q (1 + 2^(w+1) m) 2^(m - S)$, hence $R >= 2^T\/(8 q (1 + 2^(w+1) m_h)) = K^eta\/(8q(1 + 2^(w+1) m_h))$ and we stop.

_Restriction._ If $S < T$, let $W$ be the sum of the matched scopes, $c = dim W <= w t <= w T\/theta <= w T F(theta)\/lambda$. Fix the answers to a basis of $W$ so that the intrinsic sparsity of the slice is at least $k'\/2^(2c)$ (Lemma 1(d)); the logarithmic loss of the stage is at most $1 + 2c <= 3 c$. By maximality every test of density at least $theta$ has a scope meeting $W$, so its scope dimension drops by at least one, and the potential $Phi = sum_i mu_i dim("scope"_i) <= w$, which never increases under pullbacks and restrictions, drops by at least $F(theta) >= lambda$. Summing, the dimensions $c$ over all stages total at most $w T \/ lambda dot w = w^2 T\/lambda = Lambda\/6$, so the total loss before any stage is at most $Lambda\/2$ and $k_0 >= K^(1\/2)$ throughout. Since $Phi$ drops by at least $lambda$ per stage, the process stops. $square$

= Arbitrary affine pieces: Theorems 1 and 2

*Lemma 8 (owner gap).* Keep the indices with $a_i >= delta\/(4s)$, so that $codim H_i <= w := ceil(log(4s\/delta))$, and let $V_i (z) = 1{|(z + C_i) inter Y| >= delta a_i N\/4}$, a test of width $codim H_i$ (it depends only on $z + H_i$). Then $sum_("kept" i) a_i V_i (z) >= delta\/2$ for every $z$, so the normalized kept masses give gap $gamma = delta\/2$.

_Proof._ Fix $z$ and charge the at least $delta N$ representations to owners: owner $i$ receives $|Y inter (z + A_i)| <= min(a_i N, |Y inter (z + C_i)|)$. Discarded owners receive less than $s dot delta N\/(4s)$, kept owners with $V_i (z) = 0$ less than $sum_i delta a_i N\/4 <= delta N\/4$, so the kept owners with $V_i (z) = 1$ receive at least $delta N\/2$ and have total mass at least $delta\/2$. $square$

*Lemma 9 (local charge).* For a kept $i$, $sp(f V_i) <= 4 r\/(delta a_i^2) <= 64 s^2 r\/delta^3$.

_Proof._ $f V_i$ is the sum over the at most $2^(codim H_i) <= 1\/a_i$ cosets $z + H_i$ with $V_i = 1$ of $f 1_(z + H_i)$, each of sparsity at most $4 r\/(delta a_i)$ by Lemma 4 with $tau = delta a_i\/4$. Finally $a_i >= delta\/(4s)$. $square$

_Proof of Theorem 1._ Let $Lambda = log k$; we may assume $k > 1$. Apply Theorem 7 to $f$ with the kept tests, $gamma = delta\/2$, width $w$, $R <= 64 s^2 r\/delta^3$, $m_f <= Lambda + 2$, $q <= ceil((m_f + 1)\/gamma) <= 2(Lambda + 2)\/gamma$, and $1 + 2^(w+1) m_f <= 2^(w+2)(Lambda + 2)$:
$ k^(delta\/(24 w^2 ln(4\/delta))) <= 2^(13) 2^w (Lambda + 2)^2 s^2 r \/ delta^4. $
Taking logarithms, with $P = log(2 s r) >= 1$ and $w <= 3 + log s + d <= (3 + d) log(2s)$, the terms other than $2 log(2 + Lambda)$ total at most $13 + w + 2 log s + log r + 4 d <= (18 + 5 d) P$. Hence $Lambda <= A (P + log(2 + Lambda))$ with $A = A_delta w^2 <= U_delta log^2(2s)$, and @absorb with $log A <= log U_delta + 2P$ gives $Lambda <= 2 U_delta log^2(2s)(3 P + log U_delta + 2) <= M_delta log^2(2s) P$. $square$

*Lemma 10 (first hits).* Let $T : bb(F)_2^l -> G$ be a uniformly random affine map, $M = 2^l$, and suppose every piece has codimension at most $c$. (a) For every fixed $T$, at most $cal(B)(l, c) = sum_(j <= c) binom(l, j)$ owners contain a point of the image. (b) For every owner of mass $a > 0$, $Pr[T "hits" A_i] >= M a\/(1 + (M - 1) a)$; consequently $sum_(a_i < 1\/M) a_i <= 2 cal(B)(l, c)\/M$.

_Proof._ (a) Pick one image witness per hit owner and order witnesses and pieces by owner index. The pulled-back piece indicators $1_(C_i) compose T$ are products of at most $c$ affine literals over $bb(F)_2$, hence lie in the space of multilinear polynomials of degree at most $c$ in $l$ variables, of dimension $cal(B)(l,c)$. Each takes the value $1$ at its own witness and $0$ at the witnesses of later owners (a later witness is not in any earlier piece), so they are linearly independent by triangularity. (b) Distinct domain points have pairwise independent uniform images, so the number $Z$ of hits in $A_i$ has $bb(E) Z = M a$ and $bb(E) Z^2 = M a + M (M-1) a^2$; Cauchy–Schwarz gives $Pr[Z > 0] >= (bb(E) Z)^2\/bb(E) Z^2$. For $a < 1\/M$ this is at least $M a\/2$; sum over owners and compare with (a). $square$

_Proof of Theorem 2._ Put $l = ceil(3(c + 2 + d))$. As $binom(l, j) <= 2^(c - j) binom(l, j)$ for $j <= c$, $cal(B)(l,c) <= 2^c (3\/2)^l$, and $(3\/4)^3 <= 1\/2$ gives $2 cal(B)(l, c)\/M <= 2^(1 + c - l\/3) <= delta\/2$. Keep only the pieces whose owners have mass at least $1\/M$; there are at most $M$ of them, the rows lost are owned by discarded owners of total mass at most $delta\/2$, so the floor $delta\/2$ holds, the restricted rank is at most $r$ and $k$ is unchanged. Theorem 1 with $s' <= 2^l$ gives $log k <= M_(delta\/2) (1 + l)^2 (1 + l + log r)$, and $1 + l <= (8 + 3d)(1 + c)$. $square$

_Proof of Corollary 1._ Both theorems give $alpha n <= log k <= C_0 u^2 (u + v)$ with $C_0$ the displayed prefactor times $H^3$. For large $n$, $C_0 u^3 <= alpha n\/2$ and $u^2 <= sqrt(n)$, so $n <= (2 C_0\/alpha) sqrt(n) v$, i.e. $n <= (2C_0\/alpha)^2 v^2$, whence $u = O(log v)$ and $n = O(v log^2 v)$. The protocol in which the row player sends $x$ and the other returns the answer costs $n + 1$. $square$

= Coordinate subcubes of bounded overlap: Theorem 3

Write $c_j = sum_(i : j in J_i) a_i$ for the load of coordinate $j$ (zero-mass owners dropped) and, for $I subset.eq [n]$, $pi_I S$ for the projection of $S$ to the coordinates in $I$.

*Lemma 11 (projection charge).* If $sum_(j in I) c_j <= delta\/2$, then $r >= (delta\/2) |pi_I S|$.

_Proof._ Delete the pieces fixing a coordinate of $I$. Rows lost have deleted owners of total mass at most $delta\/2$, so the surviving union $U$ still has floor $delta\/2$, and $U = bb(F)_2^I times A$ for a set $A$ of complementary parts. Write columns as $(v, b)$, $Y_b = {v : (v, b) in Y}$, $p_b = |Y_b|\/2^(|I|)$. A sum $(t, z)$ has $sum_(a in A) |Y_(z + a)|$ representations, so for every $z$ some $a in A$ has $p_(z + a) >= delta\/2$. Transform the rows over the $I$-coordinates for each fixed $a$: row $(xi, a)$ at column $(v, b)$ becomes $chi_xi (v) g_xi (a + b)$ with $g_xi (z) = 2^(-|I|) sum_t f(t, z) chi_xi (t)$, and $g_xi equiv.not 0$ exactly for $xi in pi_I S$. For such $xi$ choose $z$ with $g_xi (z) != 0$ and $a$ with $p_(z+a) >= delta\/2$; then block $b = z + a$ is _eligible_ (density at least $delta\/2$) and row $(xi, a)$ is nonzero on it. Order the eligible blocks, assign each $xi$ to the first eligible block on which some row $(xi, a)$ is nonzero, and choose that row; it vanishes on all earlier eligible blocks. The diagonal block of $b$ is, after nonzero row scalings, a character submatrix with $d_b$ distinct rows and column fraction $p_b$, of rank at least $p_b d_b$ by Lemma 2. Lemma 3 gives $r >= sum_b p_b d_b >= (delta\/2)|pi_I S|$. $square$

*Lemma 12 (light coordinates).* For $D >= 1$ call $j$ _light_ if $c_j <= D\/s$, and let $m_i$ count the light coordinates in $J_i$. Then $sum_i a_i^2 2^(m_i) \/ (a_i + m_i D\/s) <= B$, and
$ sum_("light" j) c_j = sum_i a_i m_i <= L(D) := ceil(2 log(3 B D)) + 6. $

_Proof._ Fix all non-light coordinates uniformly at random; piece $i$ survives with probability $2^(m_i - |J_i|) >= a_i 2^(m_i)$. Join two survivors when their light literals conflict. An independent set of survivors has a common point, so it has at most $B$ members. Give survivors independent exponential clocks of rates $a_i$; the strict local minima form an independent set, and $i$ is one with probability $a_i\/(a_i + sum_(l tilde i) a_l)$. Each neighbor fixes one of the $m_i$ light coordinates of $i$, so the neighbor mass is at most $m_i D\/s$. Taking expectations gives the first inequality. For an integer $t >= 1$, Cauchy–Schwarz gives
$ (sum_(m_i >= t) a_i)^2 <= B sum_(m_i >= t) (a_i + m_i D\/s) 2^(-m_i) <= B (1 + t D) 2^(-t) <= 3 B D 2^(-t\/2), $
using $sum a_i <= 1$, at most $s$ pieces, the monotonicity of $m 2^(-m)$ for $m >= 1$, and $(1 + t) 2^(-t\/2) <= 3$. Bound the tails by one up to $t_0 = ceil(2 log(3 B D))$ and by $2^(-j\/4)$ at $t = t_0 + j$; as $sum_(j >= 1) 2^(-j\/4) < 6$, summing the tails over $t$ gives the claim. $square$

_Proof of Theorem 3._ Let $D = max(1, s\/R)$. The coordinates with $c_j in (2^j D\/s, 2^(j+1) D\/s]$ are light at parameter $2^(j+1) D$, so by Lemma 12 there are at most $s L(2^(j+1) D)\/(2^j D)$ of them, and $L(2^(j+1) D) = L(D) + 2(j + 1)$. With $sum_j 2^(-j) = 2$ and $sum_j (j+1) 2^(-j) = 4$ there are at most $(s\/D)(2 L(D) + 8)$ non-light coordinates, and at most $2 L(D)\/delta$ light coordinates of load above $delta\/2$. Pack the remaining light coordinates greedily into groups of load at most $delta\/2$; consecutive groups have combined load above $delta\/2$, so there are at most $1 + 4 L(D)\/delta$ groups. Every element of $S$ is determined by its projections to the single coordinates and the groups, so by Lemma 11
$ log k <= (s\/D)(2 L + 8) + 2 L\/delta + R (1 + 4 L\/delta) <= (R\/delta)(8 L + 9) <= 81 delta^(-1) R log(2 + B D), $
with $L = L(D) <= 9 log(2 + B D)$. If $s <= H log k$, put $z = log k\/R$; then $2 + B D <= (2 + B max(1, H))(2 + z)$, and @absorb with $A = 81\/delta$ gives the second statement. $square$

= The count-ratio bound: Theorem 4

Theorem 4 is proved by an iterative procedure that shrinks the domain of the label while keeping control of three quantities: the sparsity of the label, a common bound on the sparsities $sp(h V_i)$, and the width of the tests. At the end Theorem 7 applies with a width $b = O_delta (log(2 + s\/L))$, which is the source of the $log^2(2 + s\/L)$.

== Entropy deficit

For $y$ uniform in $Y$, $beta = |Y|\/N >= delta$, and a subspace $W$ of linear forms, let $y_W$ be the answers of a basis of $W$ and
$ Delta(W) = dim W - H(y_W), $
with $H$ the Shannon entropy in bits. By the chain rule and since entropy on $e$ bits is at most $e$, $Delta$ is nondecreasing under inclusion, $Delta(0) = 0$ and $Delta <= log(1\/beta) =: A$. If $u$ forms are independent modulo $W$, then $Delta(W + "new") - Delta(W) = u - H("new" | y_W)$ is the average over $y_W$ of the divergence (in bits) of the conditional distribution of the new answers from uniform. On an event determined by $y_W$ of probability $rho$, convexity of divergence shows that this increment is at least $rho$ times the divergence of the conditional distribution of the new answers given the event.

*Lemma 13 (bad atoms).* If a probability vector $p$ on $Q$ answers has $p_v <= 1\/(2Q)$ for $beta'$ answers, its divergence from uniform is at least $beta'\/(5 Q)$ bits.

_Proof._ The divergence equals $Q^(-1) sum_v phi(Q p_v)\/ln 2$ with $phi(x) = x ln x + 1 - x$, since $sum_v (1 - Q p_v) = 0$. Here $phi >= 0$, $phi$ is nonincreasing on $[0, 1]$, and $phi(1\/2) = (1 - ln 2)\/2 > (ln 2)\/5$ because $ln 2 < 5\/7$. $square$

== The cuts and the gap

Put $tau = delta^2\/(128 s)$, $w_0 = ceil(log(8s\/delta))$, $V_i (z) = 1{|Y inter (z + C_i)| >= tau N}$ (a test depending only on $z + H_i$), and discard at the start the pieces with $2^(-codim H_i) < delta\/(8 s)$; the rest have codimension at most $w_0$. Each test $V_i$ is the sum of $f 1_(z + H_i)$ over at most $2^(codim H_i)$ cosets, each of sparsity at most $r\/tau$ by Lemma 4, so
$ sp(f V_i) <= M_0 := 2^(w_0) r\/tau. $ <cell>

The procedure fixes the answers $z_W$ of a growing space $W$ of linear forms, so the current set of sums is the _slice_ ${z : z_W = "fixed"}$. For a piece let $U_i = K_i inter W$ and $u_i = dim K_i - dim U_i$ (its _residual width_), and let
$ d_i = N^(-1) |{y in Y : y_(U_i) = (z + x_i)_(U_i)}|, $
which is constant on the slice. A _cut_ permanently discards every piece with $d_i < delta^2 2^(u_i)\/(64 s)$; the others are _retained_.

*Lemma 14 (gap under cuts).* At every point $z$ of the current slice, $sum_("retained" i) a_i V_i (z) >= delta\/2$.

_Proof._ For the accounting along the chain of slices leading to $z$, _exclude_ every column whose $W$-fiber (the set of columns with the same answers on $W$) has $Y$-density below $delta\/8$ at some cut; the first such fibers are disjoint, so the excluded columns number less than $delta N\/8$. Charge the at least $delta N$ representations of $z$ to owners. Pieces discarded at the start receive less than $delta N\/8$. A piece cut at some earlier cut, with the $W$, $U_i$, $u_i$, $d_i$ of that time: its non-excluded columns at $z$ lie in fibers of density at least $delta\/8$ compatible with $(z + x_i)_(U_i)$, whose total ambient mass is at most $8 d_i\/delta$, and inside each such fiber the full answer on $K_i$ occupies a fraction $2^(-u_i)$; so it receives at most $(8 d_i \/ delta) 2^(-u_i) N < delta N\/(8 s)$. Retained pieces with $V_i (z) = 0$ receive less than $tau N$ each, and retained pieces with $V_i (z) = 1$ at most $a_i N$. Hence $sum_("retained", V_i (z) = 1) a_i >= delta - 3 delta\/8 - s tau >= delta\/2$. $square$

The conclusion persists on every subslice until the next cut, and it remains true after normalizing the retained masses by their sum (at most one). The compatible count $d_i$ is essential here and below: counts pooled over the answers on $U_i$ can hide bad offsets entirely. On six bits let $X = {x_0 = 0}$ be the union of the four codimension-3 pieces ${x_0 = 0, (x_2, x_3) = c}$, $c in bb(F)_2^2$, all with normal space $K$ spanned by $e_0, e_2, e_3$; let $Y = {y_0 + y_2 = 0}$, $f = 1{x_1 = x_4 = 1}$ (floor 16, rank 4), and $W$ spanned by $e_0, e_1$, so $U_i = K inter W$ is spanned by $e_0$. For a sum with $z_0 = 0$ the compatible event is $y_0 = 0$. The counts of the residual answers $(y_2, y_3)$ pooled over $y_0$ are $(8, 8, 8, 8)$, with zero divergence, while the counts compatible with $y_0 = 0$ are $(8, 0, 8, 0)$, with one bit of divergence per column (`Check.py`).

== Bad offsets

Put $lambda = 32 (A + 1)\/L$. At the start of each batch the procedure replaces $W$ by a superspace $W'$ maximizing $Delta(W') - lambda dim W'$ (a finite maximization). The dimension $e$ added gains at least $lambda e$ in $Delta$, and $Delta$ never decreases, so these _entropy steps_ add at most $A\/lambda <= L\/32$ dimensions in total. Maximality gives, for every piece, $Delta(W' + K_i) - Delta(W') <= lambda u_i$.

For a retained piece, call a residual answer $o in bb(F)_2^(u_i)$ (the answers on a complement of $U_i$ in $K_i$) _bad_ if $V_i = 0$ at the sums with that residual answer; by definition the corresponding column coset contains fewer than $tau N$ columns. Condition $y$ uniform in $Y$ on the compatible event $y_(U_i) = (z + x_i)_(U_i)$, of probability $d_i\/beta >= d_i$. A bad answer, translated by $x_i$, has conditional probability less than $tau\/d_i <= 2^(-u_i)\/2$. Lemma 13 and the mixture inequality give $lambda u_i >= d_i |"bad"_i| \/ (5 dot 2^(u_i))$, and with $d_i >= delta^2 2^(u_i)\/(64 s)$
$ |"bad"_i| <= 320 lambda s u_i \/ delta^2 = D_0 s u_i \/ L, quad D_0 = 10240 (A + 1)\/delta^2. $ <badoff>

== Retractions

The procedure maintains a domain $bb(F)_2^(m'')$, a nonzero label $h$ on it, and an affine map $P$ from it into $G$ whose image lies in the current slice (onto it, except in the last batch), with initially $h = f$, $P = "id"$. The tests on the domain are $V_i compose P$, and a common bound $M$ on $sp(h dot (V_i compose P))$ over retained $i$ is maintained, initially $M_0$. When $b'$ independent bits are fixed in the domain, choose their values so that the sparsity of $h$ drops by at most a factor $2^(2 b')$ (Lemma 1(d)); restriction does not increase $sp(h dot (V_i compose P))$.

*Lemma 15 (retraction).* Let $e_j (x) = (-1)^(ell_j (x) + d_j)$ ($j = 1, dots, n_0$) be the signs of affine equations $ell_j (x) = d_j$, and suppose each equation $j$ has a test $T_j$ (tests may repeat) with $sp(h T_j) <= M$ and $T_j = 1$ wherever equation $j$ fails. Then:

(a) $h (1 - e_j) = h T_j (1 - e_j)$, so $sp(h(1 - e_j)) <= 2 M$; and for every signed character $chi$, $sp(h (chi product_j e_j - chi)) <= 2 n_0 M$.

(b) If the equations are inconsistent, some subset has $product e_j equiv -1$, and then $sp(h) <= 2 n_0 M$.

(c) If they are consistent, let $Q$ be the affine map that sets to zero the error coordinates of an independent spanning subset of the equations (in affine coordinates completed from them). Then $Q$ maps the domain onto the common solution set, and for every test $T'$ of width at most $w$ with $sp(h T') <= M$, $sp(h dot (T' compose Q)) <= (1 + 2^(w+1) n_0) M$.

_Proof._ (a) $1 - e_j$ vanishes where equation $j$ holds, and $T_j = 1$ elsewhere; then $sp(h T_j (1 - e_j)) <= 2 M$ by Lemma 1(b). Telescoping, $product_j e_j - 1 = sum_j (product_(p < j) e_p)(e_j - 1)$, and multiplication by a signed character does not change sparsity. (b) Gaussian elimination gives equations whose linear parts sum to zero and whose constants sum to one; apply (a) with $chi = 1$ to $-2h = h(product e_j - 1)$. (c) In coordinates whose first coordinates are the chosen errors, a character $chi$ of $T'$ satisfies $chi compose Q = chi product_(j in J) e_j$ for the chosen errors $J$ it involves. Write $h (T' compose Q) = h T' + sum_chi hat(T')(chi) h(chi compose Q - chi)$ with at most $2^w$ characters and apply (a). $square$

Retracting the label instead of the tests ($h compose Q$ in place of $h$) can destroy its spectrum; the procedure never changes $h$ in this step, only $P$.

== The procedure

Assume $L >= 8$ and $w_0 <= L$. Let $J = log(2 + D_0 s\/L)$ and $b = ceil(2^(18) J)$. Start with width budget $w = w_0$; all residual widths are at most $w$ at the start of each batch. While $w > b$, run a batch:

1. _Entropy step._ Enlarge $W$ to a maximizer $W'$ as above. Fix the new answers by restricting the domain to a preimage (at most $e$ independent bits); $P$ stays onto the new slice. Perform a cut.

2. _Selection._ Greedily select retained pieces whose residual scopes add more than $w\/2$ new dimensions modulo $W$ and the scopes already selected, until none qualifies (an _ordinary_ batch) or the selected span reaches dimension $4 L + 8$ (a _long_ batch). The number $t$ of selected pieces satisfies $t <= 2(4L + 8 + w)\/w <= 12 L\/w$. If none is selected, all widths are already at most $w\/2$.

3. _Compression (long batch only)._ Compose $h$ and $P$ with a linear map from $ceil(2 L) + 2$ bits chosen so that all label frequencies stay distinct (failure probability at most $binom(k, 2) 2^(-2L-2) <= 1\/32$) and the selected scope forms span the whole new dual (failure probability below $2^(2L+3) 2^(-4L - 8)$; before the composition they have rank at least $4 L + 8$ because $P$ is onto the slice). The sparsity of $h$ is unchanged and the product bounds persist.

4. _Hashes._ For each selected piece choose a linear hash of length at most $ceil(2 log max(1, |"bad"_i|))$ that is injective on its bad answers (a random one fails with probability at most $binom(|"bad"_i|, 2)\/|"bad"_i|^2 < 1$). Fix the values of all hashes of the residual answers, as functions on the domain, by the restriction rule.

5. _Retraction._ On the restricted domain each selected test $T_i = V_i compose P$ is either identically one, and then $sp(h) <= M$ and we stop, or it vanishes exactly where the residual answer equals the unique bad answer $o_i$ with the fixed hash value that is attained, an affine system of at most $w$ equations. Lemma 15 applies with $n_0 <= t w$ equations and $M$: if the systems are inconsistent, $sp(h) <= 2 t w M$ and we stop; otherwise replace $P$ by $P compose Q$ and $M$ by $(1 + 2^(w+1) t w) M$. Do not change $h$.

6. In an ordinary batch the new image of $P$ is exactly the old slice with the selected residual answers fixed to $o_i$: every such point had a preimage before the hashes, which satisfies the fixed hash values (they are the hash values of the $o_i$), satisfies all equations, and is fixed by $Q$. Add the selected scopes to $W$; by maximality all residual widths are now at most $w\/2$, and halve $w$. In a long batch the selected answers determine at most one point of the domain, by the spanning property, so the image of $P compose Q$ is one point of the slice; by Lemma 14 some retained test is identically one there and $sp(h) <= (1 + 2^(w+1) t w) M$; stop.

At every stop we keep the single constant-one test (width zero, gap one) and the current $M$ as a bound on its product; at the normal exit ($w <= b$) we keep the retained tests $V_i compose P$, which have width at most $b$ and gap $delta\/2$ under the normalized retained masses (Lemma 14).

*Lemma 16 (budget).* Throughout, $log sp(h) >= L - 1 - L\/8 >= L\/2$ and, with $R = log(2 s r)$ and $p = log(2L)$,
$ log M <= c_0 R + 6 p^2. $ <Mbound>

_Proof._ By @badoff each selected piece costs at most $1 + 2 J + 2 log w$ hash bits. The operated widths halve and exceed $b$, so each dyadic interval $(2^j b, 2^(j+1) b]$ contains at most one, and the hash bits total at most
$ (12 L)/b sum_(j >= 0) 2^(-j) (1 + 2 J + 2 log b + 2(j + 1)) = (12 L)/b (10 + 4 J + 4 log b) < L\/32, $
using $J >= 1$, $log b <= 19 + J$ and $12(86 + 8J) < 2^(18) J\/32$. The entropy steps add at most $L\/32$ bits; each fixed bit costs at most two in $log sp(h)$, compressions cost nothing, and retractions do not touch $h$. Since $log k = L - 1$, the first claim follows. For @Mbound: $log M_0 = w_0 + 7 + log s + log r + 2 ell_delta = w_0 + 6 + R + 2 ell_delta$, as $R = 1 + log s + log r$; each batch adds at most $log(2^(w+2) t w) <= w + 2 + log(12 L) <= w + 6p$ (this also dominates the factors $2 t w$ at the stops); the widths sum to at most $2 w_0$ and there are at most $1 + log w_0 <= p$ batches. Hence $log M <= 3 w_0 + 6 + R + 2 ell_delta + 6 p^2 <= (3 d_0 + 1 + 6 + 2 ell_delta) R + 6 p^2 = c_0 R + 6 p^2$, using $w_0 <= d_0 R$ and $R >= 1$. $square$

_Proof of Theorem 4._ If $L < 8$ or $w_0 > L$, then $L <= max(8, d_0) R$ since $w_0 <= d_0 R$, and we are done because $log(2 + s\/L) >= 1$. Otherwise run the procedure and apply Theorem 7 on the final domain with $gamma = delta\/2$, width at most $b$, at most $s$ tests (or the one constant test), $K = sp(h)$ with $log K in [L\/2, L - 1]$, $m_h <= L + 1$, $ceil((m_h + 1)\/gamma) <= 4 L\/gamma$, $1 + 2^(b+1) m_h <= 2^(b+2) dot 2 L$, and $max sp(h V) <= M$. Taking logarithms and using @Mbound,
$ (gamma L) / (24 b^2 ln(2\/gamma)) <= c_0 R + 6 p^2 + b + 6 + log(1\/gamma) + 2 p. $
With $g = log(2 + s\/L)$ we have $J <= g + log D_delta$, so $b <= B_delta g$, and $g <= 2 R$; hence $L <= H_delta b^2 (R + p^2)$. Finally $p <= 13 L^(1\/8)$. If $b <= L^(1\/4)$ and $L >= (338 H_delta)^4$, then $H_delta b^2 p^2 <= 169 H_delta L^(3\/4) <= L\/2$ and $L <= 2 H_delta B_delta^2 g^2 R$; if $L < (338 H_delta)^4$ there is nothing to prove since $g^2 R >= 1$; if $b > L^(1\/4)$, then $p^2 <= 169 L^(1\/4) < 169 b <= 338 B_delta R$ and $L <= H_delta B_delta^2 (1 + 338 B_delta) g^2 R$. $square$

_Proof of Corollary 2._ (a) With $s <= C' L$ we have $log(2 + s\/L) <= log(2 + C)$ and $log(2 s r) <= (2 + log C') q + log L$ with $q = log(2 + r) >= 1$; and $log L <= 3 sqrt(L)$. So $L <= T((2 + log C') q + 3 sqrt(L))$. If $sqrt(L) > 6 T$ the last term is at most $L\/2$; otherwise $L <= 36 T^2$. (b) From $s <= C_1 n <= (C_1\/alpha) log k$ and (a). (c) $k = N$ gives $L = n + 1$. $square$

= A single logarithm: Theorems 5 and 6

The stage argument of Theorem 7 restricts to a slice at every stage and pays a factor of the width each time, which is where the $w^2$ in $eta$ comes from. Theorem 5 avoids this. It works with _auxiliary tests_, each carrying one list of frequencies that is valid on all of its accepting fibers; two independently sampled auxiliary tests are combined by intersecting their scopes, and a resampling step makes the scope dimension fall quadratically while the logarithm of the list size only quadruples.

== Fibers, slices and lists

In this section the current domain is $bb(F)_2^m$, and a frequency $u$ is identified with the linear form $x |-> u dot x$. A _scope_ is a subspace $U subset.eq bb(F)_2^m$ of frequencies. The _answer_ of $x$ on $U$ is the functional $x_U : u |-> u dot x$ on $U$, and the _fibers_ of $U$ are the sets ${x : x_U = c}$; they are the cosets of $U^perp$, each of density $2^(-dim U)$. On a fiber $x_0 + U^perp$ we have $chi_xi (x_0 + t) = chi_xi (x_0) chi_xi (t)$, and as a function of $t in U^perp$ the character $chi_xi$ depends only on the class $xi + U$; distinct classes give distinct, hence orthogonal, characters of $U^perp$ (Lemma 1(a)). A parity test of width $w$ is a function of the answer on its scope, which has dimension at most $w$.

A _slice_ is a fiber $x_0 + D^perp$ of a scope $D$. We treat a slice as a domain in its own right: its translation space is $D^perp$, its frequencies are the classes modulo $D$, and scopes, fibers and lists on it are understood in this quotient (linear coordinates on $D^perp$ identify it with $bb(F)_2^(m - dim D)$). Restriction to a slice does not increase sparsity (Lemma 1(c)); a parity test of width $w$ restricts to one of width at most $w$ whose scope is the image of the old scope modulo $D$; restriction commutes with products, so $sp(h V) <= M$ persists; and pointwise statements, such as a gap or a pointwise failure bound, persist for the same distribution on tests. By Lemma 1(d), for every scope $D$ some slice of $D$ carries a restriction of $h$ of sparsity at least $2^(-2 dim D) sp(h)$. A slice of a slice is a slice.

*Lemma 17 (uncertainty).* If $g : bb(F)_2^m -> bb(R)$ is nonzero, then $sp(g) Pr_x [g(x) != 0] >= 1$.

_Proof._ Let $|g|$ be maximal at $x_0$. By Lemma 1(a) and Cauchy–Schwarz, $g(x_0)^2 <= (sum_u |hat(g)(u)|)^2 <= sp(g) sum_u hat(g)(u)^2$, and by orthogonality $sum_u hat(g)(u)^2 = bb(E)_x g(x)^2 <= Pr[g != 0] g(x_0)^2$. Divide by $g(x_0)^2 > 0$. $square$

*Auxiliary tests.* An _auxiliary test_ for a label $g$ on the current domain is a triple $(U, cal(A), S)$ consisting of a scope $U$, a set $cal(A)$ of _accepted_ answers on $U$, and a finite set $S$ of frequencies of the current domain, its _list_, such that on every fiber of $U$ with an accepted answer, $g$ is a linear combination of the characters $chi_xi$, $xi in S$ (restricted to the fiber). The coefficients may depend on the fiber; the list may not. The test _fails_ at $x$ if $x_U in.not cal(A)$. Its _dimension_ is $dim U$, and its _list size_ is the number of distinct elements of $S$ in the frequency space of the current domain (on a slice, the number of distinct classes).

*Lemma 18 (list rules).* Let $g$ be a label on the current domain.

(a) If $V$ is a parity test with scope $U$, then $(U, {V = 1}, Sigma(g V))$, where $Sigma(g V)$ is the Walsh support of $g V$, is an auxiliary test for $g$ that fails exactly where $V = 0$.

(b) If $(U, cal(A), S)$ is an auxiliary test for $g$ and $Z = x_0 + D^perp$ is a slice, then on $Z$ the test with scope $(U + D)\/D$ that accepts exactly where $x_U in cal(A)$, with list $S$ modulo $D$, is an auxiliary test for $g|_Z$. It fails at a point of $Z$ exactly when the original test does, and its dimension and list size are not larger.

(c) If $(U_j, cal(A)_j, S_j)$, $j = 1, dots, p$, are auxiliary tests for $g$, then the test with scope $U_1 + dots.c + U_p$ that accepts where some constituent accepts, with list $S_1 union dots.c union S_p$, is an auxiliary test for $g$. It fails exactly where all constituents fail, its dimension is at most $sum_j dim U_j$ and its list size at most $sum_j |S_j|$.

_Proof._ (a) On a fiber where $V = 1$ we have $g = g V$, a combination of the characters in $Sigma(g V)$. (b) On $Z$ the answer on $D$ is fixed, so $x_U$ is a function of the answer on $(U + D)\/D$; every fiber of $(U + D)\/D$ in $Z$ is contained in a fiber of $U$, and restricting a combination of the $chi_xi$, $xi in S$, to it gives a combination of characters indexed by $S$ modulo $D$. (c) The answer on $sum_j U_j$ determines every constituent answer, and a fiber with an accepted joint answer is contained in an accepted fiber of some constituent $j$, on which $g$ is a combination of characters from $S_j$. $square$

*Lemma 19 (completion).* Let $cal(X), cal(Y)$ be finite sets, $f : cal(X) times cal(Y) -> bb(R)$, $E subset.eq bb(R)^(cal(X))$ and $F subset.eq bb(R)^(cal(Y))$ linear subspaces, and $G_X subset.eq cal(X)$, $G_Y subset.eq cal(Y)$ such that restriction is injective from $E$ to $bb(R)^(G_X)$ and from $F$ to $bb(R)^(G_Y)$. Suppose the column $f(dot, y)$ lies in $E$ for every $y in G_Y$ and the row $f(x, dot)$ lies in $F$ for every $x in G_X$. Then there is $f_0$ whose columns all lie in $E$ and whose rows all lie in $F$, with $f_0 = f$ on $(G_X times cal(Y)) union (cal(X) times G_Y)$.

_Proof._ Let $iota : bb(R)^(G_X) -> E$ be linear with $iota(e|_(G_X)) = e$ for $e in E$ (invert the restriction on its image and extend linearly), and put $f_0 (dot, y) = iota(f(dot, y)|_(G_X))$. Every column of $f_0$ lies in $E$, and the columns with $y in G_Y$ are those of $f$. Since $iota$ is linear, each row of $f_0$ is a linear combination of the rows $f(x', dot)$, $x' in G_X$, so it lies in $F$. For $x in G_X$ the rows $f_0 (x, dot)$ and $f(x, dot)$ lie in $F$ and agree on $G_Y$, so they are equal. $square$

*Lemma 20 (intersection).* Let $g$ be a label on the current domain, let the domain be covered by parity tests of width at most $w$ with $sp(g V) <= M$ for each of them, and let $a >= 10 + log M + w$ be real. Let $(A, cal(A), S_A)$ and $(B, cal(B), S_B)$ be auxiliary tests for $g$ with list sizes at most $2^a$, put $W = A inter B$, and for an answer $c$ on $W$ let $q_A (c)$ and $q_B (c)$ be the fractions of the fiber ${x : x_W = c}$ on which the respective tests fail. Then there is a list $S$ of size at most $2^(2a)$ such that $(W, {c : q_A (c) < 2^(-4a) "and" q_B (c) < 2^(-4a)}, S)$ is an auxiliary test for $g$. If $g$ is nowhere zero, $a >= 10 + log M$ suffices.

_Proof._ Choose complements $A = W plus.o A_0$, $B = W plus.o B_0$ and $R$ with $bb(F)_2^m = W plus.o A_0 plus.o B_0 plus.o R$ (the sum $A + B = W plus.o A_0 plus.o B_0$ is direct because $A inter B = W$), and let $pi_X$, $pi_Y$ be the projections onto $A_0 plus.o R$ and onto $B_0$ along this decomposition. A functional on $bb(F)_2^m$ is a tuple of functionals on the four summands, and $x |-> x_(bb(F)_2^m)$ is a bijection, so a fiber $Phi = {x : x_W = c}$ is a product $cal(X) times cal(Y)$, where $x_X in cal(X)$ is the answer on $A_0 plus.o R$ and $x_Y in cal(Y)$ the answer on $B_0$, with uniform measure, and on $Phi$
$ chi_xi (x) = (-1)^(c(xi_W)) chi_(pi_X xi) (x) chi_(pi_Y xi) (x), $ <chifactor>
where $xi_W$ is the $W$-component of $xi$, $chi_(pi_X xi)$ depends only on $x_X$ and $chi_(pi_Y xi)$ only on $x_Y$. Fix $c$ with $q_A (c), q_B (c) < 2^(-4a)$. On $Phi$ the first test depends only on the answer on $A_0$, so it fails exactly on $(cal(X) without G_X) times cal(Y)$ for a set $G_X subset.eq cal(X)$ whose complement has fraction $q_A (c)$; similarly the second fails exactly on $cal(X) times (cal(Y) without G_Y)$, where $cal(Y) without G_Y$ has fraction $q_B (c)$.

For $x_X in G_X$ the row ${x_X} times cal(Y)$ fixes the answer on $A$ and lies in an accepted fiber of $A$, so by @chifactor it lies in the span $F$ of the characters $chi_eta$, $eta in pi_Y S_A$, of $cal(Y)$. For $x_Y in G_Y$ the column $cal(X) times {x_Y}$ fixes the answer on $B$, so it lies in the span $E$ of the $chi_eta$, $eta in pi_X S_B$. A nonzero $e in E$ vanishing on $G_X$ would have $sp(e) Pr[e != 0] <= 2^a q_A (c) < 1$, contrary to Lemma 17; so restriction from $E$ to $G_X$ is injective, and likewise from $F$ to $G_Y$. Lemma 19 gives $g_0$ on $Phi$ with columns in $E$ and rows in $F$ that agrees with $g$ outside $(cal(X) without G_X) times (cal(Y) without G_Y)$. Expanding $g_0 = sum_eta chi_eta (x_X) b_eta (x_Y)$ in the characters of $cal(X)$, each $b_eta$ is an average of the rows of $g_0$ against $chi_eta$, hence lies in $F$, and $b_eta = 0$ unless $eta in pi_X S_B$, since the columns lie in $E$. So $g_0$ is a combination of the products $chi_eta (x_X) chi_(eta') (x_Y)$ with $eta in pi_X S_B$ and $eta' in pi_Y S_A$, and $sp(g_0) <= 2^(2a)$.

Suppose $D = g - g_0$ is not zero on $Phi$. It vanishes outside a set of density $q_A (c) q_B (c) < 2^(-8a)$ in $Phi$. Pick $x in Phi$ with $D(x) != 0$ and a covering test $V$, restricted to $Phi$, with $V(x) = 1$. Then $D V != 0$ and, by Lemma 1(b), $sp(D V) <= sp(g V) + 2^w sp(g_0) <= 2^a + 2^(3a) <= 2^(3a + 1)$, using $M <= 2^a$ and $w <= a$. If $g$ is nowhere zero, use instead $(g V)^2 - (g V) g_0 = g V D$, which is nonzero at $x$ (as $V^2 = V$) and has sparsity at most $M^2 + M 2^(2a) <= 2^(3a + 1)$; this uses only $M <= 2^a$. In both cases Lemma 17 on $Phi$ gives $1 <= 2^(3a + 1) 2^(-8a) < 1$, a contradiction. Hence $g = g_0$ on $Phi$. Let $S = {eta + eta' : eta in pi_X S_B, eta' in pi_Y S_A}$, a set of at most $2^(2a)$ frequencies in $A_0 plus.o B_0 plus.o R$ that depends on the decomposition and on the two lists but not on $c$. By @chifactor, $chi_(eta + eta')$ restricted to $Phi$ is $chi_eta (x_X) chi_(eta') (x_Y)$, so $g$ is a combination of characters from $S$ on every accepted fiber of $W$. $square$

No factor $2^(dim W)$ is paid: the list $S$ is one set of frequencies for all accepted answers on $W$.

== Resampling

*Lemma 21 (resampling).* Let $g$ be a label on the current domain with $ell = log sp(g) > 0$, covered by parity tests of width at most $w$ with $sp(g V) <= M$, and let $a >= 10 + log M + w$ (or $a >= 10 + log M$ if $g$ is nowhere zero). Let $nu$ be a finitely supported distribution on auxiliary tests for $g$ of dimension at most $d$ (a real number, $d > 0$), with list sizes at most $2^a$ and $Pr_nu ["the test fails at" x] <= 2^(-32 a)$ for every $x$. Then there is a slice $Z$ of codimension at most $ell\/8$ on which $ell' = log sp(g|_Z) >= 3 ell\/4$, and a finitely supported distribution $nu'$ on auxiliary tests for $g|_Z$ of dimension at most $d' = 128 d^2\/ell$, with list sizes at most $2^(a')$, $a' = 4 a$, and failure probability at most $2^(-32 a')$ at every point of $Z$.

_Proof._ _Slice choice._ Put $lambda = 8 d\/ell$, write $U$ for the scope of a test drawn from $nu$, and choose a scope $D$ maximizing $bb(E) dim(U inter D) - lambda dim D$. Comparison with $D = 0$ gives $lambda dim D <= bb(E) dim(U inter D) <= d$, so $dim D <= ell\/8$, and some slice $Z$ of $D$ has $ell' >= ell - 2 dim D >= 3 ell\/4$ (Section 8.1). Push $nu$ forward by restriction to $Z$ (Lemma 18(b)), without conditioning; the pointwise failure bound, the dimension bound and the list bound persist. Let $pi$ be the quotient map modulo $D$, so that the restricted scope is $pi U$. For a subspace $T$ of the quotient, $U inter pi^(-1) T$ maps onto $pi U inter T$ with kernel $U inter D$; comparing the maximal value with the value at $pi^(-1) T$ therefore gives
$ bb(E) dim(pi U inter T) <= lambda dim T. $ <capture>

_Pairs._ Draw two independent restricted tests, with scopes $A$ and $B$, and let $J$ be the event $dim(A inter B) <= 16 d^2\/ell$. With the second draw fixed, @capture for $T = B$ gives $bb(E) dim(A inter B) <= lambda d = 8 d^2\/ell$, so $Pr[J] >= 1\/2$ by Markov's inequality. Combine the pair by Lemma 20 on $Z$, with $W = A inter B$; the restricted covering tests keep width at most $w$ and the bound $M$.

_Failure._ Fix $z in Z$. For a pair, the answers on $A$ of the points of the fiber ${x : x_W = z_W}$ are uniformly distributed over the functionals on $A$ that extend $z_W$, and so are the answers on $A$ of the points of ${x : x_B = z_B}$: a functional on $A$ extending $z_W$ and the functional $z_B$ together define one functional on $A + B$, and every functional on $A + B$ is the answer of equally many points. Since the first test depends only on $x_A$,
$ q_A (z_W) = Pr_(x : x_B = z_B) ["the first test fails at" x]. $
With the second draw frozen this averaging set is fixed, so independence and the pointwise bound give $bb(E) q_A (z_W) <= 2^(-32 a)$ over the first draw, and Markov's inequality gives $Pr[q_A (z_W) >= 2^(-4a)] <= 2^(-28 a)$. Symmetrically for $q_B$. So the test of Lemma 20 fails at $z$ with probability at most $2^(1 - 28 a)$, and, conditioned on $J$ (an event that does not depend on $z$), with probability at most $2^(2 - 28 a)$. No independence within a conditioned pair is used.

_Amplification._ Let $nu'$ be the law of the disjunction (Lemma 18(c)) of eight independent pairs, each drawn from the pair law conditioned on $J$ and combined by Lemma 20. Its dimension is at most $8 dot 16 d^2\/ell = d'$, its list size at most $8 dot 2^(2a) <= 2^(4a) = 2^(a')$, and its failure probability at every $z in Z$ is at most $(2^(2 - 28 a))^8 = 2^(16 - 224 a) <= 2^(-128 a) = 2^(-32 a')$, as $a >= 1$. All data take finitely many values. $square$

== Proof of Theorem 5

If $K = 1$ there is nothing to prove. Put $a = 2 P$; since $P >= 10$, $M >= 1$ and $gamma <= 1$, we have $a >= 10 + log M + w$ (in the nowhere-zero case, $a >= 10 + log M$). The tests with $mu_i > 0$ cover, since the gap is positive; they serve as the covering tests in Lemmas 20 and 21, on every slice. Let $t = ceil(64 P\/gamma) = ceil(32 a\/gamma)$, and let $nu_0$ be the law of the disjunction (Lemma 18(c)) of $t$ independent draws from $mu$, each made an auxiliary test by Lemma 18(a). At every $x$ it fails with probability at most $(1 - gamma)^t <= e^(-gamma t) <= e^(-32 a) <= 2^(-32 a)$; its dimension is at most $d_0 = t w$; and its list size is at most $t M$. Since $P >= 10 >= gamma$, $t <= 64 P\/gamma + 1 <= 65 P\/gamma$, and as $65 P <= 2^P$ for $P >= 10$ (true at $10$, and $2^P\/P$ increases),
$ t M <= 65 P dot M\/gamma = 65 P dot 2^(P - 10 - w) <= 65 P dot 2^(P - 10) <= 2^(2P) = 2^a $
(in the nowhere-zero case $M\/gamma = 2^(P - 10)$ and the same bound holds).

Suppose that $log K >= 1024 d_0$. We maintain a slice with the restricted label $g$, $ell = log sp(g)$, real numbers $a, d$ and a law $nu$ with: (i) $nu$ satisfies the hypotheses of Lemma 21 with these $a, d$; (ii) $ell >= 1024 d$; (iii) $ell > 2 a$. Initially (on the whole domain, with $nu_0$, $a = 2P$, $d = d_0$) (i) and (ii) hold, and $d_0 >= (32 a\/gamma) w >= 32 a$ gives $ell >= 1024 dot 32 a > 2a$. While $d > a$, apply Lemma 21. By (ii), $d' = 128 d^2\/ell <= d\/8$; then $ell' >= 3 ell\/4 >= 768 d >= 128 d >= 1024 d'$; and, by the loop condition $d > a$, $ell' >= 768 d > 768 a >= 8 a = 2 a'$. So (i)–(iii) hold for $a' = 4 a$ and $d'$, and $d'\/a' <= (d\/a)\/32$; hence after finitely many steps $d <= a$. (Also $ell'\/d' >= (3\/512)(ell\/d)^2$, so the ratio improves quadratically.)

_Terminal step._ Averaging the pointwise failure bound over the current slice, some test $(U, cal(A), S)$ in the support of $nu$ fails on a fraction at most $2^(-32 a) < 2^(-d)$ of the slice, as $d <= a$ and $a > 0$. Its failure set is a union of fibers of $U$, each of density $2^(-dim U) >= 2^(-d)$; hence it is empty, and the test accepts everywhere. So on every fiber of $U$ the label $g$ is a combination of the $chi_xi$, $xi in S$. If $eta in.not S + U$, then on each fiber $chi_eta$ is a character of a different class from every $chi_xi$, $xi in S$, hence orthogonal to $g$ there, and $hat(g)(eta)$, the average of these fiber correlations, vanishes. Thus $sp(g) <= |S + U| <= 2^a 2^d$, so $ell <= a + d <= 2 a$, contradicting (iii). Therefore $log K < 1024 d_0 = 1024 w ceil(64 P\/gamma)$, and $ceil(64 P\/gamma) <= 65 P\/gamma$ gives $log K < 66560 (w\/gamma) P <= 2^(17) (w\/gamma) P$, as $1024 dot 65 = 66560 < 2^(17)$. $square$

== Proof of Theorem 6 and Corollary 3

_Proof of Theorem 6._ We use the tests of Section 7.2 without any cuts. Discard the pieces with $2^(-codim H_i) < delta\/(8s)$; the others have codimension at most $w_0$, and $w_0 >= 3$. For a retained piece let $V_i (z) = 1{|Y inter (z + C_i)| >= tau N}$ with $tau = delta^2\/(128 s)$, a parity test of width $codim H_i <= w_0$ (it depends only on $z + H_i$), and by @cell, $sp(f V_i) <= M_0 = 2^(w_0) r\/tau$; here $M_0 >= 1$ as $r >= 1$. Fix $z$ and charge the at least $delta N$ representations of $z$ to the owners of their rows (Section 3.1). Discarded owners receive fewer than $s dot delta N\/(8s) = delta N\/8$; a retained owner $i$ with $V_i (z) = 0$ receives fewer than $tau N$, since the columns of its representations lie in $Y inter (z + C_i)$, so these owners receive fewer than $s tau N <= delta N\/128$ in total; a retained owner with $V_i (z) = 1$ receives at most $a_i N$. Hence the retained $i$ with $V_i (z) = 1$ have $sum a_i >= delta - delta\/8 - delta\/128 >= delta\/2$, and the distribution $mu_i = a_i \/ sum_("retained" j) a_j$ gives gap $gamma = delta\/2$. Apply Theorem 5 with $w = w_0$ and $M = M_0$. From $2^(w_0) >= 8 s\/delta$ and $s >= 1$ we get $s\/delta <= 2^(w_0 - 3)$ and $1\/delta <= 2^(w_0 - 3)$, so
$ M_0\/gamma = 2^(w_0) r dot 256 s\/delta^3 <= 2^(4 w_0 - 1) r, quad P <= 9 + 5 w_0 + log r <= 8 w_0 + log r, $
and @listbound gives $log k < 2^(17) (2 w_0\/delta) P <= 2^(18) (w_0\/delta)(8 w_0 + log r)$.

For the consequence let $q = log(2L) >= 1$ and $y = log(2 + r) >= log 3$. From $s <= C L^B$, $w_0 <= 1 + log(8 C\/delta) + B log L <= E q$, and $8 w_0 + log r <= 8 E (q + y)$, so $L - 1 = log k <= Q q (q + y)$ and, as $Q q (q + y) >= 1$, $L <= 2 Q q (q + y)$. If $L >= 4 Q q^2$, then $2 Q q^2 <= L\/2$ and $L\/q <= 4 Q y$. Otherwise $L < 4 Q q^2$; since $log x <= 4 x^(1\/4)$ for $x >= 1$ (apply $ln z <= z\/e$ to $z = x^(1\/4)$ and use $e ln 2 > 1$), $q^2 <= 16 sqrt(2 L) <= 23 sqrt(L)$, so $L < (92 Q)^2 = 8464 Q^2$ and $L\/q <= L < 8464 Q^2 y\/log 3 < 5700 Q^2 y$, using $log 3 >= 3\/2$. In both cases $L\/log(2L) <= D_* y$. $square$

_Proof of Corollary 3._ First let $s <= C n^B$. Since $alpha n <= log k < L$, we have $n < L\/alpha$ and $s <= C alpha^(-B) L^B$, so Theorem 6 gives $L\/log(2L) <= D y$ with $y = log(2 + r)$ and $D$ depending only on $alpha, B, C, delta$. In the second case, the pruning step in the proof of Theorem 2 keeps at most $2^l$ pieces with $l = ceil(3(c + 2 + d))$, $d = log(1\/delta)$, preserves the floor $delta\/2$, does not increase the rank and does not change $k$; and $2^l <= 2^(3(1 + c)) 2^(4 + 3d) <= 2^(4 + 3d) 3^(3H) n^(3H)$, so the first case applies with $delta\/2$, $B = 3H$ and $C = 2^(4 + 3d) 3^(3H)$. Now put $t_* = 4 D y u$ with $u = log(4 D y) >= 2$. Then $log(2 t_*) = 1 + u + log u < 3 u$, so $t_*\/log(2 t_*) > D y$. The function $x |-> x\/log(2x)$ is increasing for $x >= 2$ and $t_* >= 2$, so $L <= t_*$. With $lambda = log log(4 + r) >= 1$ we have $log y <= lambda$ and $u <= 2 + log D + lambda <= (3 + log D) lambda$, hence
$ n < L\/alpha <= (4 D (3 + log D)\/alpha) log(2 + r) log log(4 + r). $
The trivial protocol uses $n + 1$ bits, and the lower bound $max(1, log r)$ is that of Corollary 2(b). $square$

= Related work

For full XOR functions the rank of the communication matrix equals the Fourier sparsity, and the log-rank conjecture of Lovász and Saks \[6\] specializes to the question whether deterministic communication is polylogarithmic in sparsity; see Tsang, Wong, Xie and Zhang \[2\], Montanaro and Osborne \[3\], Zhang and Shi \[4\], Hatami, Hosseini and Lovett \[8\] and Sanyal \[13\] for structural results relating sparsity, parity decision trees and protocols. Hatami, Hosseini, Lovett and Ostuni \[14\] construct Boolean functions refuting two conjectures (of Montanaro and Osborne, and of Mande and Sanyal) asserting strong additive structure of the Fourier support, which had been proposed as routes to improve Lovett's bound for XOR functions. Lovett \[7\] proved $D = O(sqrt(r) log r)$ for all Boolean matrices, building on Nisan and Wigderson \[5\]. For the iterated Sort functions \[1, 12\] parity decision tree depth is superlinear in log sparsity, and Göös, Pitassi and Watson \[9\] gave the first superlinear separation between communication and log-rank for general matrices. Our setting is different: the table is a submatrix of an XOR matrix cut out by a union of affine row pieces and an arbitrary column set with a representation floor, and the question is how much of the sparsity survives as rank. We are not aware of earlier bounds of the form of Theorems 1 to 6 for such restricted tables.

= Lean formalization

The Lean 4 / Mathlib files (namespace `AffineCoverRank`) formalize the finite and algebraic core. $bb(F)_2^d$ is `Cube d := Fin d → ZMod 2`, characters are `chi u x`, the unnormalized Walsh transform is `walsh g u = ∑ x, g x * chi u x`, and `sp g` is the cardinality of its support `wsupp g`. All listed theorems use only `propext`, `Classical.choice` and `Quot.sound` (the file `Axioms.lean` prints them); there is no `sorry`, no added axiom and no `native_decide`.

#table(
  columns: (2.1fr, 2.5fr, 1.35fr),
  inset: 5pt,
  table.header([*Statement*], [*Lean theorem*], [*File*]),
  [Lemma 1(a), (b): orthogonality, inversion, Parseval; subadditivity and submultiplicativity], [`sum_chi`, `walsh_inversion`, `parseval`, `sp_add_le`, `sp_sum_le`, `sp_mul_le`], [`Walsh`, `Interp`],
  [Lemma 2], [`char_submatrix_rank`: $|S||T| <= 2^d rk$], [`Walsh.lean`],
  [Lemma 4 (intrinsic form)], [`fiber_rank`: $|T| sp(g) <= 2^d rk (g(t+v))_(t, v in T)$], [`Walsh.lean`],
  [Lemma 5: telescoping, the changed block, identity @signed, $product(1 - rho_j) <= 2^(-S)$], [`telescope`, `commutator_vanishes`, `signed_partition`, `prod_one_sub_le`], [`Interp.lean`],
  [Lemma 8, Lemma 9 (arithmetic)], [`owner_gap`, `local_charge`], [`Covers.lean`],
  [Lemma 10(a): triangular independence, degree, dimension count], [`first_hit_independent`, `prod_affine_mem_lowDeg`, `finrank_lowDeg_le`, `first_hit_count`], [`Covers.lean`],
  [Lemma 10(b): second moment and small owners], [`second_moment`, `hit_lower`, `small_owner_mass`], [`Covers.lean`],
  [Lemma 12 (from the clock inequality on); grouping counts of Theorem 3], [`clock_tail`, `tail_sum`, `dyadic_sum`, `greedy_count`], [`Covers.lean`],
  [Inequality @absorb; arithmetic of Theorems 1, 2, 3], [`absorb`, `count_bound`, `binom_sum_le`, `codim_choice`, `codim_arith`, `coordinate_arith`, `coordinate_poly`], [`Bounds.lean`],
  [Sort control: the spectrum and $k_d = 4^(2^d - 1)$], [`sort_walsh`, `sort_sp`, `sortSparsity_eq`, `sort_log_le`], [`SortControl.lean`],
  [Lemma 13], [`kl_bad_atoms`, `kl_bad_atoms_bits`], [`Strong.lean`],
  [Lemma 14 and @badoff (arithmetic)], [`cut_cost`, `retained_gap`, `bad_offset_count`], [`Strong.lean`],
  [Lemma 15], [`retract_char`, `inconsistent_bound`, `retract_test`], [`Strong.lean`],
  [Lemma 16 (hash budget), Theorem 4 and Corollary 2 (final absorptions)], [`hash_budget`, `dyadic_weights`, `strong_absorb`, `strong_poly`], [`Strong.lean`],
  [Lemma 17 and its two uses in Lemma 20], [`uncertainty`, `vanish_of_sparse`], [`ListBound.lean`],
  [Lemma 19], [`completion`], [`ListBound.lean`],
  [Lemmas 20, 21 (constants): erasure, discrepancy prices, list sizes; Markov, union, conditioning, amplification], [`intersection_arith`, `markov_finset`, `pair_failure`, `failure_amplify`], [`ListBound.lean`],
  [Theorem 5: initial miss and list bound, recursion, terminal count, final constant], [`initial_miss`, `initial_a`, `sixtyfive_le`, `initial_list`, `list_step`, `list_ratio`, `terminal_accepts`, `final_bound`], [`ListBound.lean`],
  [Theorem 6 (arithmetic)], [`cover_P_bound`, `onelog_input`, `logb_le_four_rpow`, `onelog_poly`], [`ListBound.lean`],
)

*How the statements match.* `fiber_rank g T` states $|T| dot sp(g) <= 2^d dot rk$ for the matrix $(g(t + v))$ with rows $t in bb(F)_2^d$ and columns $v in T$, which is Lemma 4 on $H = bb(F)_2^d$. `signed_partition` is @signed for a linear operator `P` with `P 1 = 1`. `owner_gap` states Lemma 8 for normalized contributions `e i ≤ min(a i, c i)` totalling at least $delta$. `first_hit_count` states that indicator functions in the span of products of at most $c$ affine literals, with triangular witnesses, number at most $sum_(j <= c) binom(l, j)$. `count_bound` derives $log k <= M_delta log^2(2s) log(2 s r)$ from the displayed output of Theorem 7 with the exact $w$, $m_h$ and $eta$ of Section 5. `kl_bad_atoms_bits` is Lemma 13 for an arbitrary probability vector. In `Strong.lean` the error signs are `sch v c x = sgn (v·x + c)`; `retract_char`, `inconsistent_bound` and `retract_test` are Lemma 15(a), (b) and the sparsity estimate of (c); `retract_char` and `inconsistent_bound` take $sp(h(1 - e_j)) <= 2M$ as a hypothesis (its derivation from $T_j$ is the one-line first claim of (a)), and `retract_test` takes the character expansion of the retracted test as given. `strong_absorb` takes $L <= H b^2 (R + log^2(2L))$ with $b <= B g$ and $b <= 2 B R$ and returns the final bound of Theorem 4; `strong_poly` is Corollary 2(a) from $L <= T(a q + 3 sqrt(L))$. In `ListBound.lean`, `uncertainty g` states $2^d <= |{g != 0}| dot sp(g)$ for nonzero $g$ on $bb(F)_2^d$, and `vanish_of_sparse` is the form used twice in Lemma 20: a function vanishing outside $F$ with $|F| sp(g) < 2^d$ is zero. `completion` is Lemma 19 for submodules $E subset.eq bb(R)^alpha$, $F subset.eq bb(R)^beta$, with injectivity of the restrictions stated as "vanishing on $G_X$ (on $G_Y$) forces zero". `intersection_arith` collects the inequalities $2^a 2^(-4a) < 1$, $M + 2^(2a) 2^w <= 2^(3a+1)$, $M^2 + M 2^(2a) <= 2^(3a+1)$, $2^(3a+1) 2^(-8a) < 1$ and $8 dot 2^(2a) <= 2^(4a)$ for $a >= 10$, $M <= 2^a$, $w <= a$. `list_step` takes $ell' >= 3 ell\/4$ as a hypothesis and returns $d' <= d\/8$, $ell' >= 1024 d'$, $ell' > 2 a'$ and the drop of $d\/a$ by a factor $32$. `initial_list` derives $t M <= 2^(2P)$ from $t <= 64 P\/gamma + 1$ and the definition of $P$; `final_bound` takes $log K < 1024 w ceil(64 P\/gamma)$ as a hypothesis and needs only $gamma <= P$, that is $P\/gamma >= 1$, for the ceiling step. `terminal_accepts` is the terminal count for a failure set that is the preimage of a set of answers, every fiber carrying at least a fraction $2^(-d)$ of the points. `cover_P_bound` is the computation of $P$ in the proof of Theorem 6, and `onelog_input` derives $2^(18) (w_0\/delta)(8 w_0 + log r) <= Q q (q + y)$ from $w_0 <= 1 + log(8s\/delta)$ and $s <= C L^B$, and `onelog_poly` derives $L\/log(2L) <= 5700 Q^2 y$ from $L <= 1 + Q q (q + y)$, $q = log(2L)$, $y >= log 3$.

*Not formalized.* Lemma 1(c) (pullbacks); the pruning step of Theorem 2 (only its arithmetic is formalized); the projection decomposition and the dyadic classification of coordinates in Theorem 3 (only the counting arithmetic is formalized); the exclusion and disjoint-fiber accounting of Lemma 14 (only the arithmetic `cut_cost`, `retained_gap` is formalized); the first claim of Lemma 16 (only the hash-budget arithmetic is formalized); the operator construction of Lemma 5 (the bases $B_j$, the block structure and the frequency counts of the outputs of $P$ and of the telescoped differences; only the algebraic identities are formalized); Lemma 6 and the stage argument of Theorem 7 (random compression, restriction, the choice of $theta$ and the dimension budget); the coset decomposition of Lemma 1(d) and the passage from Lemma 4 in intrinsic form to cosets of $X$; Lemma 11, including the triangular minor of Lemma 3; the probabilistic parts of Lemmas 10(b) and 12 (pairwise independence, the exponential clocks and the first inequality of Lemma 12); the entropy-deficit facts of Section 7.1 and the mixture inequality; the procedure of Section 7.5 (selection, random compression and hashes, the image identity of step 6, the cuts as an algorithm); the step from Theorem 7 to $L <= H_delta b^2 (R + p^2)$ in the proof of Theorem 4; Corollary 1, including its closing arithmetic; the communication model and Section 3.3; the sparsity of the Sort compositions in general (only the recurrence and the base case are formalized); and, for Section 8: the calculus of slices and lists of Section 8.1 and Lemma 18 (restriction, disjunction, lists from Walsh supports), the product decomposition of a fiber and identity @chifactor, the expansion of $g_0$ into products and the assembly of Lemma 20 from `completion`, `vanish_of_sparse` and `intersection_arith`; the probabilistic content of Lemma 21 (the slice choice by maximization, inequality @capture, the uniformity of answers on $A + B$, independence and conditioning) beyond the finite Markov, union and amplification constants; the iteration and the frequency count $|S + U| <= 2^a 2^d$ in the proof of Theorem 5 (only its arithmetic and the terminal count are formalized); the closing arithmetic of Corollary 3 (the inversion of $L\/log(2L) <= D y$); the gap and product bounds in the proof of Theorem 6 (which repeat Section 7.2); and Corollary 3. These proofs are given in full in the text.

_Finite checks._ The script `Check.py` uses only the Python standard library and exact arithmetic and runs in about two seconds. It checks the interpolation of Lemma 5 on six bits with and without the signed corrections, Lemma 4 and Lemma 2 on random tables, Lemmas 8 and 9 on random affine covers of four and five bits, Lemma 10 over all 4096 affine maps from two to four bits, Lemmas 11 and 12 on random coordinate covers (with the exact independence numbers), the Sort spectrum on 4 and 16 bits, the six-bit compatible-count example of Section 7.2, Lemma 13 on random histograms, Lemma 15 on four-bit domains, the hash budget and the constants $M_delta$ and $F_delta$, and, for Section 8, Lemma 17 on random tables, Lemma 19 on three plus three bits (two success strips determine a table with spectrum in $S_X times S_Y$, and a perturbation inside the failed rectangle is not recovered), the recursion of Theorem 5 with worst-case updates and the constants of Theorems 5 and 6. It is not part of any proof.

= References

\[1\] R. O'Donnell, X. Sun, L.-Y. Tan, J. Wright and Y. Zhao. _A composition theorem for parity kill number._ Proceedings of the 29th IEEE Conference on Computational Complexity (CCC), 2014. arXiv:1312.2143. \
\[2\] H. Y. Tsang, C. H. Wong, N. Xie and S. Zhang. _Fourier sparsity, spectral norm, and the log-rank conjecture._ Proceedings of the 54th IEEE Symposium on Foundations of Computer Science (FOCS), 2013, pp. 658–667. arXiv:1304.1245. \
\[3\] A. Montanaro and T. Osborne. _On the communication complexity of XOR functions._ arXiv:0909.3392, 2009. \
\[4\] Z. Zhang and Y. Shi. _On the parity complexity measures of Boolean functions._ Theoretical Computer Science 411(26–28), 2010. \
\[5\] N. Nisan and A. Wigderson. _On rank vs. communication complexity._ Combinatorica 15(4), 1995. \
\[6\] L. Lovász and M. Saks. _Lattices, Möbius functions and communication complexity._ Proceedings of the 29th IEEE Symposium on Foundations of Computer Science (FOCS), 1988. \
\[7\] S. Lovett. _Communication is bounded by root of rank._ Journal of the ACM 63(1), 2016; preliminary version in STOC 2014. \
\[8\] H. Hatami, K. Hosseini and S. Lovett. _Structure of protocols for XOR functions._ Proceedings of the 57th IEEE Symposium on Foundations of Computer Science (FOCS), 2016. \
\[9\] M. Göös, T. Pitassi and T. Watson. _Deterministic communication vs. partition number._ Proceedings of the 56th IEEE Symposium on Foundations of Computer Science (FOCS), 2015. \
\[10\] K. Mehlhorn and E. M. Schmidt. _Las Vegas is better than determinism in VLSI and distributed computing._ Proceedings of the 14th ACM Symposium on Theory of Computing (STOC), 1982. \
\[11\] E. Kushilevitz and N. Nisan. _Communication Complexity._ Cambridge University Press, 1997. \
\[12\] A. Ambainis. _Polynomial degree vs. quantum query complexity._ Journal of Computer and System Sciences 72(2), 2006. \
\[13\] S. Sanyal. _Fourier sparsity and dimension._ Theory of Computing 15, 2019. \
\[14\] H. Hatami, K. Hosseini, S. Lovett and A. Ostuni. #link("https://arxiv.org/abs/2312.09400")[_Refuting approaches to the log-rank conjecture for XOR functions._] arXiv:2312.09400, 2023.
