#set document(title: "Small circuits solve consistent systems of bounded-degree equations on truth tables", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let GF = math.upright("GF")
#let E = $bb(E)$
#let Pr = math.upright("Pr")
#let L = math.upright("L")

#align(center)[#text(size: 19pt, weight: "bold")[Small circuits solve consistent systems of \
bounded-degree equations on truth tables]

Daniel Berlin#footnote[Theorems 1 and 2 are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/polynomial-probes")[github.com/dberlin/random-agent-research/tree/main/polynomial-probes].] \
19 December 2026]

*Abstract.* Every consistent system of $r$ equations of fixed degree over $GF(2)$ in the entries of a truth table of length $r^(O(1))$ has a solution computed by a Boolean circuit of size $O(r/log r)$. An equation may involve every entry. We construct a distribution on such circuits that fools bounded-degree polynomials to error exponentially small in $r$. The construction pays once for a collection of reusable wires. A constant number of gates then buys a polynomial reduction in parity bias. As a consequence, deciding whether a truth table has circuit size at most $s$ takes $Theta(s log s)$ randomized adaptive polynomial queries of any fixed positive degree when the table length is polynomial in $s$ and sufficiently large compared with $s log s$.

= From prescribed values to prescribed equations

Prescribing $r$ values of a Boolean function leaves all other values free. Prescribing $r$ parities of its truth table need not leave a single entry untouched. For instance, two dense parity equations can agree everywhere except at one address, fixing its value without specifying any value directly. A quadratic equation can instead couple pairs of addresses throughout the table. We ask how small a circuit can be guaranteed to satisfy all the equations when some solution exists.

Write $M=2^n$ and identify a vector $x in GF(2)^M$ with a function on $n$ bits. Let $L(x)$ be its least gate count with two-input AND and OR, unary NOT, free input and constant wires, and unrestricted reuse. There is one output. Logs are to base two; write $ell(t)=floor(log t)$.

*Theorem 1 (interpolation).* Fix nonnegative integers $C,d$. For all sufficiently large $r$, suppose $M <= r^C$. For any $r$ polynomials $P_i$ of degree at most $d$ over $GF(2)$ in the $M$ entries, and any table $x$, there is a table $y$ with
$ P_i(y)=P_i(x) quad (1 <= i <= r), quad L(y) <= K floor(r/ell(r)), $
where $K$ depends only on $C,d$.

Take $x$ to be any witness to consistency. No bound on the number of monomials, the rank of a quadratic form, or the complexity of $x$ is assumed. The theorem asserts existence, not an efficient way to recover $y$ from the equations.

*Theorem 2 (single-output MCSP).* Fix $C$ and $d >= 1$. A query returns the value of one polynomial of degree at most $d$ over $GF(2)$ in the table entries. A randomized algorithm may choose each query from previous answers and use arbitrary computation. For sufficiently large $s$, if
$ n <= C ell(s), quad 16s ell(s)+3 <= M, $
then deciding $L(x) <= s$ with error at most $1/3$ on each table requires $Omega_(C,d)(s log s)$ queries in the worst case. Nonadaptive parity queries suffice with $16s ell(s)+2$ queries.

The distinction between these theorems matters. A deterministic path is a system of equations. Its having a small-circuit solution says nothing about how often one fixed solution follows that path across different coin tosses. The randomized lower bound uses a single distribution that works for every tree at once.

= A distribution supported on small circuits

For a nonempty set $S$ of addresses put $chi_S(x)=(-1)^(sum_(j in S) x_j)$. The bias of a random table $X$ is the largest $|E chi_S(X)|$ over those sets. In this section let $s$ be an auxiliary scale and $n <= C ell(s)$.

*Lemma.* For all sufficiently large $s$ and any positive integer $a$ with $s <= a ell(s)$, there is a distribution on tables of circuit size $O_C(a)$ with bias at most $2^(-a ell(s))$.

We first reduce the bias to an inverse polynomial in $s$. Set
$ k=floor(ell(s)/400), quad B=2^(2k), quad i=400(C+1). $
For large enough $s$, we have $n <= B$, $M <= B^(i+3)$, $4i+2 <= 2^k$, and $B^73 ell(s) <= s$. We use two families of wires: a random subset to thin a large set of addresses, and a random mask to handle small sets. All choices in different uses are independent.

== The reusable wires

Let $F$ have order $B^10$. Regard an address $j$ as the coefficient vector of the polynomial $H_j(t)=sum_(h=0)^(n-1) j_h t^h$ in $F[t]$. For distinct addresses and uniform $t in F$,
$ Pr[H_j(t)=H_(j')(t)] <= n/|F| <= B^(-9). $
Indeed the difference is a nonzero polynomial of degree at most $n$.

*Thinning.* Choose independent uniform $t,u,v in F$. Keep $j$ when $u H_j(t)+v$ lies in a fixed set of $B^8$ field elements. The probability of keeping any one address is $p=B^(-2)$. Conditional on distinct evaluations, the two affine images are independent uniform elements: the two outputs determine $u,v$. Thus for distinct addresses the joint probability is at most $p^2 + B^(-9) <= p^2 + B^(-6)$. Write $T$ for the indicator table.

*Masking.* Number the elements of $F$ from $0$ to $B^10-1$. Let $e_j$ be the number of $H_j(t)$ for a fresh uniform $t$. In a field of order $B^12$ choose independent uniform $u,v$ and fix a nonzero binary linear functional $lambda$. The mask is
$ Z_j=lambda(u v^(e_j)). $
For $1 <= |S| <= B^3$, mark one member of $S$. Its exponent is unique within $S$ except with probability at most $B^3 B^(-9)$. When unique, $sum_(j in S) X^(e_j)$ is a nonzero polynomial even if other exponents repeat. It vanishes at $v$ with probability at most $B^10/B^12$. Otherwise the sum of the masked bits is balanced over $u$. In particular $|E chi_S(Z)| <= 2/B$.

*Cost.* Each fixed wire above has the form $g(H_j(t))$ for some fixed Boolean lookup $g$ on $F$. Build indicators for all possible running sums. On reading the next address bit, each new indicator selects between two old indicators, one for each predecessor sum. This takes four gates per indicator per bit. An OR of the final accepting indicators completes the wire. Thus $4n|F|+|F| <= B^38$ gates suffice. There are at most $B^30$ thinning wires and $B^34$ mask wires, costing together at most $B^73 <= a$ gates. The sampled circuit fixes which wires feed which gates; no gate has to decode a random seed. All these wires are paid for, once, in that circuit.

== Reducing large supports

Put $A_0=Z$ and, at each step, take fresh independent $Z,T$ and an independent copy of $A_j$ to form
$ A_(j+1) = Z ⊕ (T and A_j). $
Operations are entrywise. One AND and a four-gate XOR suffice beyond the earlier wires. We claim that for every nonempty $S$ of size at most $B^(j+3)$,
$ |E chi_S(A_j)| <= (4j+2)/B. $
This holds at zero by the mask bound. At the next step the expectation factors as the mask expectation times the average bias with sign on the surviving subset. If $|S| <= B^3$, the mask already suffices. Otherwise write $w=|S|$, let $W$ count survivors and put $mu=w/B^2>B$. The pair estimate gives
$ E W=mu, quad E (W-mu)^2 <= mu+w^2/B^6=mu+mu^2/B^2. $
Thus $Pr[W=0] <= 2/B$ and $Pr[W>w/B] <= 1/B$ by the second moment and Markov's inequality respectively. Outside these events the survivors form a nonempty set of size at most $B^(j+3)$, so induction applies. On the exceptions the absolute bias is at most one. This proves the claim.

At scale $i$ the claim covers every parity and gives bias at most $2^(-k)$. XOR $800a$ independent copies. Biases multiply, and $800k >= ell(s)$ for sufficiently large $s$. The extra gate count is at most $(5i+4)800a$, since all copies use the same library. This proves the lemma.

= From parities to polynomials

For a polynomial $P$ let $f(x)=(-1)^(P(x))$. A distribution fools degree $d$ to error $delta$ if $|E f(X)-E f(U)| <= delta$ for every such phase of degree at most $d$, with $U$ uniform. We give the degree step of Viola's argument [4] to keep track of the gate count.

Suppose $X$ has bias at most $epsilon$, $Y$ independently fools degree $d$ to error $delta$, and $P$ has degree at most $d+1$. Write $nu$ for the law of $X$ minus the uniform law. By squaring after conditioning, the squared discrepancy of $X+Y$ is at most
$ E_Y (sum_x nu(x) f(x+Y))^2. $
On expansion, every product $f(x+Y)f(z+Y)$ is a phase of degree at most $d$: its exponent is a translate of a finite difference. Replacing $Y$ by $U$ costs at most $4delta$, because $sum_x |nu(x)| <= 2$. With uniform shifts, Walsh orthogonality gives
$ sum_(S != emptyset) hat(f)(S)^2 (E chi_S(X))^2 <= epsilon^2, $
where $hat(f)(S)=E_U f(U)chi_S(U)$ and Parseval gives $sum_S hat(f)(S)^2=1$. Hence the squared discrepancy is at most $epsilon^2+4delta$.

For $u=a ell(s) >= 2$, taking both errors at most $2^(-4u)$ suffices for error $2^(-u)$. Degree zero is exact even on the zero table. By induction, using the lemma and the previous degree with parameter $4a$, the resulting tables have size $O_(C,d)(a)$ and fool degree $d$ to error $2^(-a ell(s))$. This bound includes both subcircuits and their output XOR.

#pagebreak(weak: true)
= The two applications

== Proof of Theorem 1

A polynomial of degree at most $k$ that is not identically zero on the Boolean cube is one on at least a $2^(-k)$ fraction of the cube. This is immediate for constants. Otherwise choose a nonzero finite difference. Its support is contained in the union of the original support and a translate; apply induction to the difference.

The indicator of the required answers is $product_i (1+P_i(y)+P_i(x))$ over $GF(2)$. It is nonzero and has degree at most $d r$. As a real function it is also
$ product_i (1+(-1)^(P_i(x)) (-1)^(P_i(y)))/2. $
Expanding gives a linear combination of degree-$d$ phases whose absolute coefficients sum to at most one. The degree of a sum of exponents does not grow. Thus fooling those phases to error strictly below $2^(-d r)$ preserves positive mass on the requested fiber.

Use $s=r$, replacing $C$ by $2C$ since $n <= C log r <= 2C ell(r)$. Put $a=(d+1)(floor(r/ell(r))+1)$. Then $a ell(r)>d r$, and the cost is at most a constant times $floor(r/ell(r))$. Some sampled table therefore gives the required solution.

== Proof of Theorem 2

For large $s$ we have $n <= s$. Including input and constant wires, there are at most $3s$ available wires at each step. A gate or a stop choice has at most $32s^2$ descriptions; this also bounds the final output choices. Thus the number of distinct YES tables is at most $2^b$ for $b=16s ell(s)$. Their uniform mass is at most $1/8$ by the hypothesis on $M$.

Fix a deterministic tree of depth at most $q$. Each leaf is specified by a list of queried polynomials and answers, now fixed along its path. The same real expansion as above bounds the discrepancy of its indicator by $delta$. Summing over accepting leaves costs at most $2^q delta$. This remains true after averaging over arbitrary random choices of tree.

Let $K$ be a positive integer cost constant from the degree-$d$ construction and take $a=floor(s/K)$. For large $s$, $a ell(s) >= s$. All sampled tables are YES and the error is $delta=2^(-a ell(s))$. A correct randomized algorithm accepts on this source with probability at least $2/3$, but on uniform tables with probability at most $1/3+1/8$. Thus $2^q delta >= 1/8$, giving $q >= a ell(s)-3$.

Conversely choose $b+2$ independent uniform parity queries. Accept if any YES table gives the observed answers. Each different candidate matches a fixed NO input with probability $2^(-b-2)$, so false acceptance has probability at most $1/4$. A YES input always passes. The test may enumerate all circuits; this is a query bound, not a running-time bound.

#pagebreak(weak: true)
= Scope and prior work

*What is being interpolated?* The coordinate case is classical partial Boolean synthesis [1]. In that setting the specified values are attached to a set of addresses, and it suffices to separate those addresses. A dense parity can change when a single entry outside that set changes. In Theorem 1 the quantity controlled is the number of equations, not the number of addresses on which the equations depend.

*What does the construction save?* Naor and Naor [2] developed small-bias spaces; the field mask uses the powering construction of Alon, Goldreich, Håstad and Peralta [3]. The polynomial step is due to Viola [4]. Cheraghchi, Kabanets, Lu and Myrisiotis [5] use generators with low-complexity output tables for MCSP lower bounds. Here the quantitative issue is the number of gates needed for each table, not the length of the seed. A library indexed by small fields and a constant number of thinning steps permit an inverse-polynomial bias factor per constant number of additional gates.

Dinur and Ishai [6] obtain exponentially small bias in the input dimension with linear-size circuits. With $n$ address bits and $n=O(log s)$, an exponent proportional to $n$ is not the exponent proportional to $s log s$ used here. Conversely, our construction requires the circuit budget to be large enough to pay for all the reusable wires. It does not give their linear-size result in the address dimension.

*Where the query bound stops.* There is no charge for choosing a polynomial or interpreting a vector of answers. In particular the parity upper bound does not implement the search through circuit descriptions in polynomial time. Conversely, an unrestricted Boolean query could ask for the MCSP answer itself. The degree restriction is essential.

*Formal statements.* `Probes.interpolation` and `Probes.adaptive_mcsp` in `Headline.lean` prove Theorems 1 and 2. `Probes.source` in `Source.lean` proves the distribution bound. Degree is defined by iterated binary differences: constants have degree zero, and degree at most $d+1$ means that every difference has degree at most $d$. This is the usual algebraic degree on the Boolean cube: taking a difference lowers monomial degree, and differencing in all variables of a highest-degree multilinear monomial yields one. Randomization is a finite probability mixture over trees. For fixed input length and depth there are only finitely many distinct trees of Boolean query functions.

= References

\[1\] S. Jukna. _Boolean Function Complexity: Advances and Frontiers._ Springer, 2012, §1.4.2. \
\[2\] J. Naor and M. Naor. _Small-bias probability spaces: efficient constructions and applications._ SIAM Journal on Computing, 1993. \
\[3\] N. Alon, O. Goldreich, J. Håstad and R. Peralta. _Simple constructions of almost $k$-wise independent random variables._ Random Structures & Algorithms, 1992. \
\[4\] E. Viola. _The sum of $d$ small-bias generators fools polynomials of degree $d$._ Computational Complexity, 2009. \
\[5\] M. Cheraghchi, V. Kabanets, Z. Lu and D. Myrisiotis. _Circuit lower bounds for MCSP from local pseudorandom generators._ ICALP, 2019. \
\[6\] I. Dinur and Y. Ishai. _Towards asymptotically optimal pseudorandom functions: linear-size circuits with exponentially small bias._ IACR ePrint 2026/3105.
