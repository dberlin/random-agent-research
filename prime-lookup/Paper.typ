#set document(title: "Sharp bottom-wire bounds for lookup sums in prime-power circuits", author: "Daniel Berlin")
#set page(margin: (x: 27mm, y: 23mm), numbering: "1")
#set text(size: 10.8pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#let modgate(m) = $upright("MOD")_m$
#let EE = $bb(E)$
#let Zp = $bb(Z)_p$
#align(center)[#text(size: 16pt, weight: "bold")[Sharp bottom-wire bounds for lookup sums\ in prime-power circuits]

Daniel Berlin]

*Abstract.* Several addresses read a common Boolean table. We determine, up to constant factors, the bottom-output wire cost of every nonconstant predicate of the sum of the answers modulo a prime $p$. Above two initial layers we allow unrestricted networks of modular tests, with a prescribed power of $p$ at each layer. Retaining only the terms that depend on unknown table data saves one degree in a polynomial bound for the sum entering the output gate. A matching construction uses the extremal finite difference of a periodic function to multiply address indicators by a table bit. Under uniform inputs the lower bound holds at every fixed advantage above that of the best constant predictor; with pointwise randomized error, every fixed positive advantage suffices. The lemmas and theorems are formalized in Lean.#footnote[Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/prime-lookup")]

= Model and results

For an integer $b>=2$ put $M=2^b$, $B=2 floor(M/(2b))+1$ and $N=M+B b$. The inputs are a table $Y$ of $M$ bits indexed by $b$-bit words and $B$ such words $X_1,dots,X_B$. Addresses may repeat. Let $Zp$ be the residues modulo a prime $p$. For a nonconstant $f: Zp -> {-1,1}$ put
$ Z_i=Y_(X_i), quad F_f(Y,X)=f(sum_(i=1)^B Z_i), quad mu=1/p sum_(s in Zp) f(s). $
We identify an output bit $v$ with the sign $2v-1$. For $p=2$ this gives the parity of the lookups, or its complement. For odd $p$ the choice $f(s)=(-1)^(s mod p)$, using representatives $0,dots,p-1$, takes parity *after* reduction. It is not in general parity of the original sum.

Consider circuits with layers $1,dots,d$, $d>=4$, and one output at layer $d$.

- Layer 1 consists of arbitrary conjunctions and disjunctions of literals.
- Layer 2 may mix real weighted threshold gates, unweighted symmetric gates (arbitrary tests on the number of ones), and abelian group gates. A group gate tests membership of $c+sum_j a_j v_j$ in a fixed subset of a finite abelian group, with $c,a_j$ in that group and $v_j$ bits. Put $kappa_2$ equal to the maximum of $log 3$, $2$ and $log q_2$ for the respective types allowed, where $q_2>=2$ bounds the group orders. No relation between these groups and $p$ is needed. Logs are binary unless written $ln$.
- At each layer $j>=3$ a #modgate($q_j$) gate tests an integer affine sum of bits modulo $q_j=p^(e_j)$, $e_j>=1$, against an arbitrary set of residues. Coefficients, offsets and sets may differ between gates.

Allow constants, sharing, complemented signals, parallel edges and skips to any later layer. Direct uses of literals above layer 1 go through unary bottom gates. We charge $W_(12)=sum_(j=2)^d W_(1 -> j)$, counting every wire leaving layer 1 with multiplicity, including skips to the output. Upper wires, widths, fan-ins and fan-outs are unrestricted. The literal pins entering layer 1 have a separate cost $W_("in")$.

Write $E=e_d$, $phi(q)=q-q/p$ for powers $q$ of $p$, and set
$ T_2=1, quad T_j=product_(ell=3)^j (q_ell-1), quad L_j=T_(j-1) phi(q_j) quad (3<=j<d). $
The parameters controlling the answer are
$ D=T_(d-1)+(E-1)L_(d-1)-1, quad r=max(1,D). $

#block(breakable: false)[
*Theorem 1.* Fix $p,d,e_3,dots,e_d$ and an upper bound on $kappa_2$. For every nonconstant $f$ and fixed $abs(mu)/2<delta<=1/2$, the minimum $W_(12)$ for agreement at least $1/2+delta$ with $F_f$ on uniform inputs is
$ Theta(B M^(1/r))=Theta(N^(1+1/r)/(log N)). $
The upper bound computes $F_f$ exactly. A constant output attains advantage $abs(mu)/2+o(1)$. For a distribution over circuits of cost at most $W_(12)$ required to have agreement at least $1/2+delta$ on *each* input, the same order holds for every fixed $0<delta<=1/2$.
]

More quantitatively, with the same fixed gate parameters and $eta=2delta-abs(mu)>0$, the uniform-input lower bound is $Omega(B (eta^2 M)^(1/r))$ when $eta sqrt(M) -> infinity$. Theorem 6 below treats arbitrarily small excess above the actual finite bias. The finite bounds in Lemmas 4 and 5 retain all gate parameters; the asymptotic constants need not be uniform in the depth, moduli or second-layer group orders. Here $b -> infinity$, $B=M/b+O(1)$ and $N=2M+O(b)$, so $B M^(1/r)=(2^(-1-1/r)+o(1)) N^(1+1/r)/(log N)$.

For example, listing upper moduli from layer 3 to the output, $(2,2)$ gives $D=0$, $(2,4)$ gives $D=1$, $(4,2)$ gives $D=2$, $(3,3,3)$ gives $D=3$, and $(4,4)$ gives $D=4$. The first two have the same wire order $N^2/(log N)$. The last has order $N^(5/4)/(log N)$.

*Context.* Counting functions induced on a block of variables is the basis of Nečiporuk's method; Klauck \[K\] formulates this as one-way communication for formulas. Here we bound the entropy of a whole output row when just one address varies. A gate may use many address blocks, and its value may be shared without limit above layer 2. We account for the first issue by a moment estimate and the second by describing one polynomial rather than the individual upper gates. Chattopadhyay, Goyal, Pudlák and Thérien \[CGPT, Theorem 6 in #link("https://cs.mcgill.ca/~navin/Papers/main12.pdf")[Goyal's version]\] prove superlinear *total* wire bounds for constant-depth $upright("CC")^0[m]$ circuits computing AND or #modgate($q$) for coprime $m,q$. Our target, lower layers and charge are different: even the exact construction below may use substantially more upper wires than the quantity being minimized.

The degree calculation for a *single* periodic test is classical. See Weisman \[We\] on binomial congruences, Wilson \[Wi\] on periodic polynomials, Sun et al. \[S, Theorems 2.12–2.13 and Corollary 2.14\] for the Boolean degree and its attainment by each residue indicator, and Clark and Schauz \[CS, §4.3\] for the cyclic functional degree. In particular the divisibility and sharp boundary congruence below are forms of the Weisman and Wilson results in \[CS, Theorem 4.5 and Lemma 4.6\]. We give the short recurrence argument because the same coefficient controls both the row description through many layers and the matching construction.

= The cost of a periodic test

Let $v_p(c)$ denote the exponent of $p$ in a nonzero integer $c$. For a function of an integer argument put $tau g(t)=g(t+1)$ and $Delta=tau-1$.

*Lemma 2.* Suppose $g$ is integer valued of period $q=p^a$, $a>=1$. In the multilinear integer polynomial on bits for $g(c+sum_i w_i x_i)$, a nonzero coefficient of valuation $s$ has degree at most $q-1+s phi(q)$. Moreover, for $g(t)=bold(1)[t equiv q-1 quad (mod q)]$ and $n=q-1+s phi(q)$,
$ Delta^n g(0) equiv (-binom(q,q/p))^s quad (mod p^(s+1)). $
In particular this coefficient has valuation exactly $s$.

*Proof.* Since $tau^q=1$ on these functions,
$ Delta^q=-sum_(k=1)^(q-1) binom(q,k)Delta^k. $
For $0<k<q$ we have $v_p binom(q,k)=a-v_p(k)$: use $k binom(q,k)=q binom(q-1,k-1)$ and note that the coefficients of $(1+x)^(q-1)$ modulo $p$ are alternating units, by dividing $1+x^q$ by $1+x$. Consequently
$ q-k<=phi(q) v_p binom(q,k), $
with equality only at $k=q/p$. Indeed, for valuation one, $k$ is a positive multiple of $q/p$; for valuation at least two the right side is at least $q$.

Expand $Delta^n$ by the recurrence until every term has exponent $h<q$. Along a path ending at $h$ the accumulated coefficient has valuation $v$ with $n-h<=v phi(q)$. Thus if $n>q-1+s phi(q)$, every term vanishes modulo $p^(s+1)$. At equality, only the path ending at $q-1$ and taking $k=q/p$ exactly $s$ times can survive. For the stated indicator $Delta^(q-1)g(0)=1$, proving the congruence.

Reduce each $w_i$ to a nonnegative residue modulo $q$. On bits the desired polynomial is obtained by applying
$ product_i (1+x_i (tau^(w_i)-1)) $
to $g$ at $c$. Each shift difference is a multiple of $Delta$ in the integer polynomial ring in $tau$. Thus any degree-$n$ coefficient is a sum of translates of $Delta^n g$ with integer multipliers. The divisibility just proved gives the bound. #h(1fr) $square$

*Lemma 3.* Give layers 3 through $d$ arbitrary formal Boolean inputs from below. As an integer polynomial in these bits, the affine sum entering the output, *before* the output predicate, has every nonzero coefficient of valuation $s$ in degree at most $T_(d-1)+s L_(d-1)$.

*Proof.* We prove the corresponding bound $T_j+s L_j$ for the Boolean outputs at each $3<=j<d$. Give the formal inputs parameters $T_2=1,L_2=0$. Both sequences are nondecreasing, since $L_(j-1)<=T_(j-1)<=L_j$ for $j>=3$. Thus an earlier signal skipping to layer $j$ obeys the same bounds as an input from layer $j-1$. Complementation replaces a polynomial $P$ by $1-P$ and is harmless.

Expand a gate in its input bits by Lemma 2. A term of degree $h$ with coefficient of valuation $v$ has $h<=q_j-1+v phi(q_j)$. Substitute the input polynomials and choose one monomial from each factor, with valuations summing to $w$. The product has valuation $v+w$ and degree at most
$ h T_(j-1)+w L_(j-1) <= T_j+v L_j+w L_(j-1) <= T_j+(v+w)L_j. $
Reducing powers of bits cannot increase the degree, and collecting equal monomials cannot lower the minimum valuation of their summands. This proves the induction, including repeated uses of the same signal. The final affine sum preserves the bound, also for skips. #h(1fr) $square$

= Describing an output row

Take the input bits independent and fair. Let $X_(-i)$ denote the other addresses and let $V_i$ be the random sign vector of circuit answers for all $M$ choices $X_i=u$, keeping $Y,X_(-i)$ fixed. Write $H_i=H(V_i ∣ X_(-i))$ for conditional Shannon entropy in bits. Define
$ R(m,h)=sum_(k=0)^h binom(m,k), quad D_s=T_(d-1)+s L_(d-1)-1, quad K_r=max_(a in bb(Z), a>=1) a 2^(-(a-1)/r). $
The maximum is finite and $D_(E-1)=D$. For a random variable $U$ write $norm(U)_r=(EE abs(U)^r)^(1/r)$.

#block(breakable: false)[
*Lemma 4.* There are nonnegative integer counts $m_i=m_i(X_(-i))$ satisfying
$ sum_i norm(m_i)_r <= K_r W_(12), $
$ H_i <= (1+kappa_2) EE m_i + (log p) sum_(s=0)^(E-1) EE R(m_i,D_s) <= A+C norm(m_i)_r^r, $
where $A=E log p$ and $C=1+kappa_2+A$.
]

*Proof.* Simplify duplicate and contradictory literals and regard each OR as a complemented AND of negated literals. Call an outgoing bottom wire *live for $i$* if its conjunction touches $X_i$ and no literal on the other addresses is false. Do not yet inspect the table literals. Let $m_i$ count these wires, including skips. A conjunction touching $a>=1$ addresses gives a live wire with probability at most $2^(-(a-1))$ for each of those $a$ choices of $i$: each other touched block must satisfy at least one literal. Its wire's indicators therefore have sum of $r$-norms at most $a 2^(-(a-1)/r)$. The triangle inequality in $L^r$, summed over $i$, proves the first assertion without any independence between wires.

Fix $i,X_(-i)$, and put $m=m_i$. The set of live wires is now known. One bit per live wire, indicating whether its table literals all hold, specifies its function of $u$. Every other wire is constant in $u$, possibly with unknown value. For a layer-2 gate receiving $a>=1$ live wires the known functions and the unknown constant inputs permit the following numbers of output rows:

- A threshold has at most $2^a+1<=3^a$ cuts on the known weighted sums.
- A symmetric gate uses a window of $a+1$ bits of its truth table on counts, giving at most $2^(a+1)<=2^(2a)$ choices.
- A group gate needs just the outside shift, with at most $q_2$ choices.

Thus the logarithm of the number of possible joint descriptions so far is at most $(1+kappa_2)m$. Even a known function that happens to be constant may be retained. The signals available to higher layers now consist of at most $m$ known functions $z$ of $u$ and arbitrarily many unknown constants $w$. Indeed, count one known function per layer-2 gate with a live input and one per live bottom skip. These use disjoint portions of the $m$ wires. The circuit specifies all subsequent uses, including skips, without additional information.

Form the polynomial $S(z,w)$ of Lemma 3 for the output sum, keeping the unknown constants as formal bits. The decoder knows $S(z,0)$. Every monomial of $S(z,w)-S(z,0)$ contains at least one $w$ variable. Substituting the actual constants therefore leaves, at valuation $s$, degree at most $D_s$ in $z$. This is the saving of one degree; it does not require strict growth at any intervening layer.

Reduce coefficients modulo $p^E$. A monomial of degree greater than $D_s$ has coefficient divisible by $p^(s+1)$, so its digit in position $s$ is zero. The remaining digits in this position have at most $p^(R(m,D_s))$ choices. Supplying all positions determines the sum modulo $p^E$ and hence the entire output row. Taking the logarithm of the support bound and averaging over $X_(-i)$ gives the first entropy inequality. Finally $R(m,D_s)<=1+m^r$: encode each nonempty subset of size at most $r$ by listing its members in increasing order and repeating its last member to length $r$. Also $m<=m^r$, proving the second inequality. #h(1fr) $square$

= From row entropy to advantage

Write $h_2(x)=-x log x-(1-x)log(1-x)$, with $0 log 0=0$. A sign row $V_i$ and one more bit suffice to orient the row to agree with the table on at least half its entries. More precisely, set
$ rho_i=EE abs(1/M sum_u (2Y_u-1)V_i (u)). $
Choose the better of $V_i,-V_i$ and record the error bits relative to the table signs. Their mean error rate is $(1-rho_i)/2$. Given $X_(-i)$ the table has entropy $M$ and is recoverable from the row, orientation and error bits. Subadditivity of entropy and concavity of $h_2$ give
$ H_i+1 >= M (1-h_2((1-rho_i)/2)) >= M rho_i^2/(2 ln 2). $
For the last step the second derivative of $1-h_2((1-x)/2)$ is $1/((1-x^2) ln 2)$, and the value and first derivative vanish at zero.

A single address may reveal nothing about a general residue predicate: both possible answers can lead to the same sign. To handle such predicates we average over a sequence of *formal* fair steps. For functions on $Zp$ let
$ P g(s)=(g(s)+g(s+1))/2, quad J_t=sum_(j=0)^(t-1) norm(Delta P^j f)_infinity / 2. $

*Lemma 5.* For every $1<=t<=B$, uniform agreement at least $1/2+delta$ implies
$ 2delta <= norm(P^t f)_infinity + J_t sqrt((2 ln 2)/M (1+A+C (K_r W_(12)/(B-t+1))^r)). $

*Proof.* Relabel the $t$ addresses with smallest $norm(m_i)_r$ as $1,dots,t$. Each of these norms is at most $K_r W_(12)/(B-t+1)$ by Lemma 4. Put $s_0=sum_(j>t) Z_j$ and $s_i=s_(i-1)+Z_i$. For a bit $z$ we have $g(s+z)=P g(s)+(2z-1) frac(Delta g(s),2)$. Telescoping the differences of $P^(t-i) f(s_i)$ yields the pointwise identity
$ f(s_t)=P^t f(s_0)+sum_(i=1)^t (2Z_i-1) frac((Delta P^(t-i)f)(s_(i-1)),2). $
Multiply by the circuit sign and take expectations. The left side now gives correlation at least $2delta$. Given $Y,X_(-i)$, the multiplier of $2Z_i-1$ is fixed, while the conditional expectation of the product of $2Z_i-1$ with the circuit sign is $M^(-1) sum_u (2Y_u-1)V_i (u)$. Thus term $i$ contributes at most $rho_i norm(Delta P^(t-i) f)_infinity /2$. The orientation inequality and Lemma 4 give the claim. No independence of the lookup values was used. #h(1fr) $square$

*Uniform inputs.* Write $lambda=cos(pi/p)<1$. The characters $s mapsto exp(2 pi sqrt(-1) k s/p)$, $0<=k<p$, are orthonormal under uniform averaging by the geometric sum formula. The constant coefficient of $f$ is $mu$ and every other coefficient has modulus at most one. On a nonconstant character $P$ acts by $(1+exp(2 pi sqrt(-1) k/p))/2$, of modulus at most $lambda$. Hence
$ norm(P^t f)_infinity <= abs(mu)+(p-1)lambda^t, quad J_t <= (p-1)/(1-lambda), $
since $Delta/2$ kills constants and has sup norm at most one as an operator. Take $t=floor(B/2)$. If $eta sqrt(M) -> infinity$, then $(p-1)lambda^t=o(eta)$ and the constant $1+A$ in Lemma 5 is negligible against $eta^2 M$. Rearranging proves the quantitative lower bound, hence the fixed-advantage lower bound. Independent random coins do not help under uniform inputs: some fixing has at least the average agreement.

To evaluate the constant predictor, condition on $Y$. With $theta=M^(-1)sum_u Y_u$, the lookups are now independent Bernoulli variables of parameter $theta$, since the addresses are independent draws with replacement. The multiplier for character $k!=0$ is now $1-theta+theta exp(2 pi sqrt(-1) k/p)$, whose squared modulus is $1-4 theta(1-theta) sin^2(pi k/p)$. For $theta in [1/4,3/4]$ this is bounded away from one for fixed $p$. The complementary event has probability at most $4/M$ by the variance of $theta$. Thus the lookup sum, and also the sum omitting one address, converge modulo $p$ to the uniform law: all nonconstant character means tend to zero. In particular $EE F_f=mu+o(1)$, giving the claimed limiting advantage. This threshold concerns a fixed margin, not the sign of the finite-size correction at equality.

#block(breakable: false)[
*Parity.* A sharper finite inequality applies to the original XOR of lookups for *any* upper prime $p$. At fixed $X_(-i)$ the correct bit row is $Y$ or its complement according to the parity of the other lookups. This transformation is a bijection: complementing the table does not change that parity, since $B-1$ is even, so applying the transformation twice recovers $Y$. Thus the correct row has conditional entropy $M$. For uniform error at most $epsilon<=1/2$, recording the error vector as above gives $H_i>=M(1-h_2(epsilon))$. Using the cheapest block in Lemma 4 yields, with $[x]_+=max(x,0)$,
$ W_(12) >= B/K_r ([M(1-h_2(epsilon))-A]_+ / C)^(1/r). $
For $D=0$ one can replace $C$ here by $1+kappa_2$, since every $D_s=0$. At $epsilon=1/2-delta$ this gives $Omega(B(delta^2 M)^(1/r))$ for fixed gate parameters when $delta^2 M -> infinity$. The matching construction for XOR below uses $p=2$; the odd-prime construction computes a predicate of the residue, not unrestricted XOR.
]

*Transitions and pointwise error.* For the general target let $U_i=sum_(j!=i) Z_j$ in $Zp$, and let $g=Pr[f(U_i)!=f(U_i+1)]$. It is independent of the index $i$ and tends to the positive fraction of transitions of $f$ around the cycle. On this event the correct sign row is the table signs or their negatives, with orientation known from $U_i$. For $g>0$, uniform error at most $epsilon$ implies
$ H_i >= g M (1-h_2(min(epsilon/g,1/2)))-log p. $
Indeed, given $X_(-i)$, encode $U_i$ first at entropy cost at most $log p$. Off the event, allow $M$ bits for the table. On the event, the circuit row and its errors recover the table. The conditional mean error on the event is at most $epsilon/g$, averaged over the restrictions, so concavity bounds the conditional error entropy by $M h_2(min(epsilon/g,1/2))$. The event-weighted row entropy is at most $H(V_i ∣ X_(-i),U_i)<=H_i$. Comparing with $M$ proves the inequality. For odd $p$ the alternating representative predicate has just one nontransition, at $p-1$, so $g=1-1/p+o(1)$ and $abs(mu)/2=1/(2p)$. For predicates with few transitions, Lemma 5 is what gives the full constant-predictor threshold.

For randomized pointwise error at most $epsilon=1/2-delta$, include the independent circuit choice in the conditioning throughout. The transition event is input-defined, so its mean error, averaged over the coins, is at most $epsilon$ itself. The same proof gives the lower bound $g M(1-h_2(epsilon))-log p$ on the *average* conditional row entropy for each $i$. To apply Lemma 4 before averaging, note that for each fixed circuit the row entropy is at most $M$, so for $x=norm(m_i)_r$ it is bounded by
$ A+min(M,C x^r) <= A+ C^(1/r) M^(1-1/r) x. $
Sum over $i$ and average over circuits, using $sum_i x<=K_r W_(12)$ for each. The lower bound is a positive constant times $B M$ for all sufficiently large $b$ at fixed $delta>0$. This proves the pointwise assertion even for expected circuit cost, without interchanging a minimum and an expectation.

#block(breakable: false)[
= The finite constant-predictor threshold

We can replace the limiting bias by the actual bias $nu=EE F_f$, and remove the restriction on the scale of the advantage. Here and below the gate parameters are fixed as in Theorem 1; implicit constants are uniform over the advantages, for all sufficiently large $b$.

*Theorem 6.* At uniform advantage $delta$ put $Gamma=2delta-abs(nu)$. If $Gamma>0$ then
$ W_(12) = Omega(B (M Gamma (Gamma+abs(nu)))^(1/r)). $
For odd $p$, $abs(nu)$ stays bounded below, so the quantity raised to $1/r$ can be taken to be $M Gamma$. For randomized pointwise advantage $delta>0$ with cost capped on every choice of coins,
$ W_(12) = Omega(B (M delta^2)^(1/r)). $

]

*Proof.* For any Boolean event $I$ computed by the circuit (including either orientation of its output), let $alpha=Pr[I=1]$. We prove
$ abs(EE [(F_f-nu)I]) <= C_0 sqrt(alpha/M) (W_(12)/B)^(r/2). $
When $W_(12)=0$ the event is constant, so suppose $W_(12)>=1$.

For a free address $i$, write $v_u$ for the event row, $beta=M^(-1)sum_u v_u$, and
$ T=M^(-1) sum_u (Y_u-theta) v_u = M^(-1) sum_u (Y_u-1/2)(v_u-beta), $
where $theta$ is the empirical table density. If $m_i=0$ then $v$ is constant in $u$, hence $T=0$. Otherwise, at a fixed outside address assignment, encode $Q=(v,upright("sgn") T)$, breaking a tie arbitrarily. Given the message, let $a_u=EE[Y_u ∣ Q]-1/2$ at this restriction. Since $sum_u (v_u-beta)^2<=M beta$, conditional Cauchy–Schwarz gives
$ EE[abs(T) ∣ Q] <= sqrt(beta/M) (sum_u a_u^2)^(1/2). $
The table was uniform before encoding. By conditional subadditivity and the binary entropy estimate above,
$ 2/(ln 2) EE sum_u a_u^2 <= M-H(Y ∣ Q) <= H(Q) <= 1+A+C m_i^r. $
The last bound uses the pointwise description in Lemma 4. On $m_i>0$ its right side is at most $(1+A+C)m_i^r$. Averaging only on these restrictions, using Cauchy–Schwarz again and $EE beta=alpha$, gives
$ EE abs(T) <= C_1 sqrt(alpha/M) norm(m_i)_r^(r/2). $

Take $t=floor(B/2)$ cheapest addresses as in Lemma 5. Now telescope with $P_theta g(s)=(1-theta)g(s)+theta g(s+1)$ and increments $(Z_i-theta) Delta P_theta^(t-i) f(s_(i-1))$. On $1/4<=theta<=3/4$, all nonconstant character multipliers have modulus at most a fixed $lambda_*<1$. On these tables $abs(P_theta^t f(s_0)-mu)<=(p-1)lambda_*^t$ and $norm(Delta P_theta^j f)_infinity<=2(p-1)lambda_*^j$. The good-table event does not read the free address. Multiplying by $I$ and averaging each increment over that address gives $T$ times its gradient. Thus the increments together cost at most a constant times $sqrt(alpha/M)(W_(12)/B)^(r/2)$ by the geometric sum and Lemma 4. On the exceptional tables bound the original centered product directly by $2I$. Their probability is at most $2 exp(-M/8)$ by Hoeffding's inequality. The same character estimate with all $B$ addresses gives $abs(nu-mu)=O(exp(-c B))$ for a constant $c>0$. By Cauchy–Schwarz the initial and exceptional terms together are $O(sqrt(alpha) exp(-c' B))$ for some $c'>0$, absorbed since $W_(12)>=1$.

Orient the majority constant as $sigma$ (either sign on a tie) and take $I$ to be disagreement with it. The circuit sign is $sigma(1-2I)$, so
$ Gamma <= -2 abs(nu) alpha + 2 C_0 sqrt(alpha/M) (W_(12)/B)^(r/2). $
Dropping the negative term and using $alpha<=1$ bounds $Gamma^2$ by a constant times $(W_(12)/B)^r/M$. Maximizing the quadratic in $sqrt(alpha)$ gives the same bound for $Gamma abs(nu)$ when $nu!=0$, proving the first claim. Finally for the randomized sign $V$, multiply the pointwise inequality $EE_("coins")[F_f V]>=2delta$ by $1-nu F_f>=0$ and average over inputs. This gives $EE[(F_f-nu)V]>=2delta(1-nu^2)$. Each coin fixing obeys the covariance bound with $I=(1+V)/2$, and $1-nu^2$ stays bounded below because $f$ is nonconstant. This proves the second claim. #h(1fr) $square$

= An exact circuit attaining the exponent

Write $q=q_(d-1)$ and $n=q-1+(E-1)phi(q)$, so $D+1=n T_(d-2)$. We first show how to contribute $p^(E-1)$ times the conjunction of $D+1$ layer-2 bits to the output sum modulo $p^E$.

Group the bits into $n$ groups of $T_(d-2)$ bits. In layers $3,dots,d-2$ take successive conjunctions of $q_j-1$ bits at a time: the sum equals $q_j-1$ modulo $q_j$ precisely when all are one. For $d=4$ the groups are singletons. Write $x_1,dots,x_n$ for the resulting group bits. With $g(t)=bold(1)[t equiv q-1 quad (mod q)]$, layer $d-1$ supplies the terms of
$ sum_(J subset.eq {1,dots,n}) (-1)^(n-abs(J)) g(sum_(j in J) x_j) = (Delta^n g)(0) product_(j=1)^n x_j. $
A zero input pairs equal terms of opposite signs; on all ones the sum is the defining binomial expansion of the difference. By Lemma 2 its coefficient is $p^(E-1)u$ for an integer $u$ prime to $p$. Multiply the signed multiplicities by an inverse of $u$ modulo $p$, and take their nonnegative representatives modulo $p^E$. This realizes the promised contribution using only ordinary parallel upper wires.

For $D>=1$ split each address into $D$ chunks with lengths $b_j$ differing by at most one and summing to $b$. At layer 1 form the indicators of all chunk values by conjunctions of literals, and provide each table bit once by a unary gate. An empty chunk has one constant indicator. Pass each signal through one identity gate at layer 2, possible for each allowed type. These are all the bottom-output wires. For each address $i$ and word $u$ use the preceding construction on the table bit $Y_u$ and the $D$ indicators that the respective chunks of $X_i$ agree with $u$. Their product is $Y_u bold(1)[X_i=u]$. The single output sum is therefore
$ p^(E-1) sum_i sum_u Y_u bold(1)[X_i=u] equiv p^(E-1) sum_i Z_i quad (mod p^E). $
The multiples $p^(E-1)s$ for $0<=s<p$ are distinct modulo $p^E$. Choose the output accepting set to give sign $f(s)$ on these multiples. A top restricted to testing equality to one residue would directly give just the singleton test, not this arbitrary choice of signs.

There are no skips in this construction. Its exact lower-layer costs are
$ W_(12)=M+B sum_(j=1)^D 2^(b_j) <= M+B D 2^ceil(b/D), quad W_("in")=M+B sum_(j=1)^D b_j 2^(b_j). $
For fixed parameters $M=O(B M^(1/D))$ since $b=O(M^(1/D))$. Each of the $B M$ products uses a bounded number of upper wires depending only on the layer moduli and depth, including all subset terms and repeated edges. Thus the upper wires total $O(B M)$.

Finally $D=0$ forces $E=1$ and every $q_j=2$ for $3<=j<d$. Compute each $Y_u bold(1)[X_i=u]$ directly by a bottom conjunction and pass it through unary identities to the output parity or its complement. This gives $W_(12)=B M$ and $W_("in")=(b+1)B M$. Together with the lower bounds this proves Theorem 1 for the stated bottom-output cost. #h(1fr) $square$

*Exact range of the input sum.* Conversely, every multilinear polynomial modulo $p^E$ in the formal layer-2 bits satisfying Lemma 3's profile occurs as an input sum of this kind. For a coefficient of valuation $s<E$, use $q-1+s phi(q)$ groups, padding the monomial to $T_(d-1)+s L_(d-1)$ factors with ones. The alternating sum now gives $p^s$ times a unit. Invert the unit modulo $p^(E-s)$ and scale by the desired coefficient divided by $p^s$. Add the gadgets in parallel. This is an assertion before applying the output predicate and with unrestricted upper wires.

#heading(numbering: none)[Formal proof coverage]
Every numbered result and every quantitative remark above is proved in Lean 4 with Mathlib (namespace `PrimeLookup`). The one exception is the $O(B M)$ count of upper wires in the exact construction, which the model does not charge. `lake build` succeeds with warnings treated as errors. For each result named below, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom, and no published result enters as a hypothesis. `Headline.lean` collects the statements.

*Model.* `ScheduledCircuit` has signed-pin bottom wires, a second layer of `LowerGate q` gates (threshold, symmetric, group of order at most $q$, or skip) with $kappa_2=log q$, and modular upper layers given by `UpperSignal`. Its cost counts each pair of a gate and a bottom wire it reads once. So a bottom wire read directly by several gates above layer 2 is charged once rather than once per use. The Lean charge is therefore at most $W_(12)$, and Lean lower bounds are at least as strong as the paper's. Conversely, a Lean skip is a one-pin identity gate. So every Lean circuit is also a circuit of the paper with the same $W_(12)$, and the exact witnesses use only unary identities (`UnaryIdentity`). The two minima coincide.

*Lemmas and Theorem 1.* `lemma2`, `lemma3`, `lemma4` and `lemma5` state Lemmas 2–5. Lemmas 4 and 5 allow any $r>=max(1,D)$. Lemma 5's row estimate goes through a moment-generating-function bound, `lookupRow_le_of_mean_log`, instead of the binary-entropy display before it. The character estimates use decay $2(1-2^(-p))^floor(t/p)$ and gradient cap $p 2^p$ in place of $lambda^t$ and $(p-1)/(1-lambda)$. `theorem1` proves all three assertions of Theorem 1 for every $q>=4$, so $kappa_2=log q>=2$, and every depth $d>=4$. They are the uniform lower bound with an exact upper witness on both the $B M^(1/r)$ and $N^(1+1/r)/(log N)$ scales, the constant-predictor limit $abs(mu)/2$, and the randomized pointwise bound for expected integrable cost. The pointwise part tests against $(f-mu)/2$ and selects a coin fixing (`lookupCoinsIntegral`) instead of the averaging argument with $A+min(M,C x^r)$. `theorem1_parity_witness` and `degree_examples` check the parity instance and the five worked values of $D$. `eta_lower_bound` gives the $Omega(B(eta^2 M)^(1/r))$ form once $eta sqrt(M)>=1$, with a constant uniform in $f$ and $delta$.

*Theorem 6.* `theorem6` proves all three claims for all sufficiently large $b$, with one constant uniform over targets and advantages. They are $Omega(B(M Gamma(Gamma+abs(nu)))^(1/r))$, the $M Gamma$ form for odd $p$, and $Omega(B(M delta^2)^(1/r))$ for randomized pointwise advantage with capped cost. The proof follows the text through the covariance bound for every circuit event, the absorption of the exponentially small terms, and the optimization in $alpha$. `theorem6_witness` exhibits circuits that satisfy all the hypotheses.

*Remarks.* The parity inequality is `parity_lower` (odd $B$, any upper prime $p$), with the $D=0$ refinement `parity_lower_D0` and the $Omega(B(delta^2 M)^(1/r))$ form `parity_lower_delta`. The last one holds explicitly once $delta^2 M>=2A$, using $1-h_2(1/2-delta)>=delta^2$. The transition inequality is `transition_rowEntropy`, stated for any $plus.minus 1$-valued row function. `altSign_transition_tendsto` and `altSign_mean` give $g -> 1-1/p$ and $mu=1/p$ for the alternating predicate at odd $p$. In both entropy inequalities, subadditivity and concavity are replaced by one Gibbs inequality, `gibbs_row`, proved from $ln x<=x-1$. Jensen's inequality for $h_2$ comes from Mathlib's strict concavity of binary entropy. The exact range of the input sum is `converse_profile`, for any list of upper moduli. The exact circuit is `scheduledExact`, which packages `chunkedLookup` and `Direct.construction`. Its bottom costs $W_(12)$ and $W_("in")$ are `chunkedWireCount`, `chunkedPins_bound` and `directCosts`. `lookupScale_limit` proves the conversion factor between the two scales.

#heading(numbering: none)[References]
#show link: underline
#text(size: 9.5pt)[
\[CGPT\] A. Chattopadhyay, N. Goyal, P. Pudlák and D. Thérien. #link("https://doi.org/10.1109/FOCS.2006.46")[Lower bounds for circuits with #modgate($m$) gates]. FOCS, 2006, 709–718.

\[CS\] P. L. Clark and U. Schauz. #link("https://doi.org/10.1016/j.jalgebra.2022.05.035")[Functional degrees and arithmetic applications I: The set of functional degrees]. Journal of Algebra, 2022. #link("https://arxiv.org/abs/2201.02763")[Preprint].

\[K\] H. Klauck. #link("https://arxiv.org/abs/cs/0111062")[One-way communication complexity and the Nečiporuk lower bound on formula size]. arXiv:cs/0111062, 2001.

\[S\] X. Sun, Y. Sun, J. Wang, K. Wu, Z. Xia and Y. Zheng. #link("https://doi.org/10.4230/LIPIcs.ICALP.2020.100")[On the degree of Boolean functions as polynomials over $bb(Z)_m$]. ICALP, 2020, 100:1–100:19.

\[We\] C. S. Weisman. #link("https://doi.org/10.1307/mmj/1029001876")[Some congruences for binomial coefficients]. Michigan Mathematical Journal 24 (1977), 141–151.

\[Wi\] R. M. Wilson. #link("https://doi.org/10.1016/j.disc.2004.10.030")[A lemma on polynomials modulo $p^m$ and applications to coding theory]. Discrete Mathematics 306 (2006), 3154–3165.
]
