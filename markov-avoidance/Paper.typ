#set document(title: "Deterministic approximation of fixed-width DNF under a Markov law", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 1): it => { counter(math.equation).update(0); it }
#set math.equation(supplement: none)
#set math.equation(numbering: n => { let h = counter(heading).get().first(); "(" + str(h) + "." + str(n) + ")" })

#let prob = math.op("Pr")
#let avg = $bb(E)$
#let poly = math.op("poly")

#align(center)[#text(size: 19pt, weight: "bold", hyphenate: false)[Deterministic approximation of fixed-width DNF \
under a Markov law]

Daniel Berlin#footnote[The compression and potential estimates are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/markov-avoidance")[github.com/dberlin/random-agent-research/tree/main/markov-avoidance].] \
22 December 2026]

*Abstract.* A forbidden event on a finite Markov path specifies sets of allowed states at a bounded number of times. For an explicit rational chain and a list of such events, we give a deterministic fully polynomial approximation scheme for the probability of their union. For the complement we obtain additive accuracy and a path in the support whenever the estimate is positive. At each state we retain actual prefixes, comparing them only by the restrictions they impose on the future. This lowers the arity of the events in the inner products used for compression. Conditioning on one event at a time gives relative accuracy for the union, even when it is exponentially unlikely. Applications include counting unsafe paths in directed acyclic graphs and finding accepted inputs of deterministic branching programs. If every genuine acceptance makes at most $d$ queries beyond the number of distinct bits read, additive estimation of genuine acceptance takes time polynomial in the explicit size, $2^d$ and the reciprocal error.

= Hitting a union and avoiding it

Consider a path in a directed acyclic graph with forbidden pairs of vertices. Two prefixes arriving at the same vertex can have very different chances of reaching the target safely: each may have visited the first endpoint of a different collection of pairs. Storing the collection exactly can require exponentially many records at a vertex. Instead we compare two prefixes by the probability that a common continuation avoids the restrictions imposed by both. For pairs this requires only deleting forbidden states at specified times. It does not require solving the original avoidance problem on the continuation.

*Model.* A deterministic state at time zero is followed by $X_1,dots,X_T$ in finite sets $S_1,dots,S_T$. The stochastic rows $P_i (r,s)$ from time $i-1$ to $i$ are explicit and rational, including the initial row $P_1$. A supported prefix has positive product of its transition probabilities. Time is unrolled. Let $W>=1$ bound the layer sizes. A _cell_ is a conjunction
$ E=inter.big_(i in I) {X_i in A_i}, quad I subset.eq {1,dots,T}, quad |I|<=q, quad A_i subset.eq S_i. $
The sets are given explicitly. Intersect repeated tests at one time and discard impossible cells. An empty conjunction is true. We call a path _unsafe_ if it satisfies any listed cell, and _safe_ otherwise. The union is a width-$q$ DNF in state-membership tests; width counts constrained times per term, not the sizes of the layers. In particular $q=2$ permits arbitrary pairs of time-state equalities, with no restriction on how the pairs overlap.

Let $L$ be the full binary input length, including the list, tables, labels and encodings of all numerical parameters. Accuracies $epsilon$ and supplied density lower bounds $delta$ are rationals in $(0,1]$. All running times are deterministic bit bounds.

*Theorem 1 (Markov avoidance).* Fix $q>=1$. Write $rho$ for the unsafe probability. In time $poly(L,1\/epsilon)$, with the polynomial allowed to depend on $q$, one can:

+ Return a rational $A in [0,1]$ with $|A-(1-rho)|<=epsilon$, together with a safe supported path if $A>0$.
+ Return a rational upper estimate of $rho$ in $[rho,(1+epsilon)rho]$. In fact the estimate is the root of a function $C$ on supported prefixes, computable within the same time bound _per query_, with $0<=C<=1$. For each prefix $p$ of length $t<T$ ending at $s$,
  $ C(p)>=sum_(v:P_(t+1)(s,v)>0) P_(t+1)(s,v) C(p v), quad C(x)=1_{x " unsafe"} " on full paths". $ <price-condition>

Thus $C$ is a supermartingale under the original law. We call it a _prefix price_. If its root is below one, choosing a supported child of least price at each step gives a safe path. Either construction gives search in time $poly(L,1\/delta)$ when safe mass is at least $delta$. The first needs only $epsilon=delta\/2$ and no descent. A zero additive estimate need not certify absence of safe paths.

The proof gives a simultaneous approximation of the remaining path law at every cut (Section 3). Section 4 obtains the price. Sections 5–7 apply the two guarantees to forbidden pairs in graphs and repeated queries in branching programs.

*Relation to earlier work.* Trevisan \[1\] gives deterministic additive counting for fixed-width Boolean DNF and CNF under the uniform law. There a satisfiable term has mass at least $2^(-q)$. Here even a unary test can have probability $2^(-j)$ for arbitrarily large $j$, and tests at disjoint times can coincide almost surely: a chain can simply copy its first bit. Our relative estimate uses the actual masses of the terms.

The greedy selection with exact inner products below is the positive-weight case of Yin and Zhang \[2, Section 2.2, Algorithm 1 and Proposition 4\]. Their dynamic program also uses inner products under a Markov law, for compressing signed expansions in spin-system counting. The high-temperature condition in their counting theorem need not hold for arbitrary forbidden pairs. See also approximate Carathéodory bounds \[3\] and kernel herding \[4\]. The point here is the choice of functions: retain restrictions from actual prefixes, leave every wholly future cell out of their inner products, and account for those cells against a single bounded function. This choice both preserves witnesses and permits recursion on arity.

= Selecting prefixes by their restrictions

At a cut $t$ and a reachable state $s$, let $Q_(t,s)$ be the law of the suffix $y=(X_(t+1),dots,X_T)$ starting from $s$. This is the same for every supported prefix $p$ ending there. We never condition it on survival. Say a cell _touches_ the prefix if it tests at least one time through $t$. Define
$ f_p (y)=1_{"no touching cell holds on " p y}, quad g_t (y)=1_{"no other cell holds on " y}. $
The full safe indicator is $f_p g_t$. An originally empty conjunction touches no prefix and belongs to the second test. A full-set membership test still counts as a test at its stated time.

For each touching cell, discard it if any past test failed; otherwise erase its past tests. If this leaves no tests the cell already holds and $f_p=0$. In all other cases $f_p$ indicates avoidance of a list of suffix cells of arity at most $q-1$. In $L^2(Q_(t,s))$ the Gram entry
$ K(p,p')=⟨f_p,f_(p')⟩=avg_(Q_(t,s))[f_p f_(p')] $ <gram>
is zero if either prefix has already realized a cell. Otherwise it is the avoidance probability for the _concatenation_ of the two reduced lists. No intersection of two terms has to be encoded as a new term. In particular for $q<=2$ it suffices to delete, at each future time, the union of the forbidden unary sets from both prefixes and propagate the remaining mass. The hard test $g_t$ does not appear in @gram.

*Lemma 2 (selection with inexact inner products).* Let $v_i$ be a nonempty finite list of vectors of norm at most one in a real Hilbert space. Let $w_i>0$ sum to one and put $u=sum_i w_i v_i$. Given a table $tilde(K)$ with $|tilde(K)_(i a)-⟨v_i,v_a⟩|<=gamma$ for all entries, one can select $m>=1$ indices, with repetitions, whose uniform mean $overline(v)$ satisfies
$ norm(overline(v)-u)^2 <= 1/m + 4(1+1/m)gamma <= 1/m + 8 gamma. $ <selection>
Only the table, the weights and the selected multiplicities are needed.

*Proof.* After $k-1$ choices write $c_i$ for the multiplicities and $R_(k-1)=sum_i c_i v_i-(k-1)u$. Initially $R_0=0$. The increase in squared norm on selecting $a$ is
$ Delta_a=2⟨R_(k-1),v_a-u⟩+norm(v_a-u)^2. $
Its $w$-average is $sum_i w_i norm(v_i)^2-norm(u)^2<=1$, since the linear part averages to zero. Expanding, the only part depending on $a$ is
$ J_k (a)=2 sum_i (c_i-k w_i)K_(i a)+K_(a a), quad K_(i a)=⟨v_i,v_a⟩. $ <score>
Minimize the same expression with $tilde(K)$, breaking ties by list order. Each score changes by at most $(2 sum_i |c_i-k w_i|+1)gamma <= (4k-1)gamma$. Comparing at both the chosen index and a true minimizer costs at most $2(4k-1)gamma$. Thus the chosen increment is at most $1+8k gamma$, whatever the previous choices. Summing gives $norm(R_m)^2<=m+4m(m+1)gamma$; divide by $m^2$. All norms used the true vectors. The numerical table need not be positive semidefinite. $square$

= The forward construction and its error

Compute the exact state marginals $pi_t (s)=prob[X_t=s]$ without deletions. At time zero store $m$ copies of the empty prefix. At each subsequent $t$, for each $s$ with $pi_t (s)>0$, form candidates by extending to $s$ every stored copy at every predecessor $r$ with $pi_(t-1)(r)P_t (r,s)>0$. Give each such copy $j$ weight
$ w_(r,j divides s)=(pi_(t-1)(r)P_t (r,s))/(m pi_t (s)). $ <flow>
There are $m$ copies per predecessor, so the marginal recursion makes the sum one, even at a rare state. Apply Lemma 2 with the candidates' vectors $f_p$ in the common suffix space. Store the $m$ selected prefixes as a list $L_(t,s)$. They have positive support by induction. A prefix with zero vector is still a candidate; there is no normalization by surviving mass.

*One step.* Let $H_t$ be the experiment that draws $s$ from $pi_t$, takes a uniform copy from $L_(t,s)$ and independently draws a true continuation from $Q_(t,s)$ given $s$. Thus $H_0$ is the original law. Replacing the uniform list at $t$ by its weighted candidates gives exactly $H_(t-1)$ on full paths. Indeed, the joint mass of a predecessor copy and its next state is
$ pi_t (s)w_(r,j divides s)=pi_(t-1)(r) P_t (r,s)\/m, $
and from there the same Markov rows produce the suffix. This identity precedes any test for safety.

Let $D_(t,s)$ be the uniform selected mean of $f_p$ minus the weighted candidate mean at $s$. If $A_t$ denotes safety under $H_t$, the identity gives
$ A_t-A_(t-1)=sum_s pi_t (s) ⟨D_(t,s),g_t⟩_(Q_(t,s)), quad |A_t-A_(t-1)|<=sqrt(1\/m+8 gamma). $ <step>
Here and below state sums omit unreachable states. The inequality follows from @selection and Cauchy–Schwarz since $norm(g_t)_2<=1$. It costs neither a factor of $W$ nor the reciprocal of a state probability. The use of the same $g_t$ for every candidate at $s$ is essential.

At the end evaluate the original cells on the selected paths, returning
$ A_T=sum_s pi_T (s)/m sum_(p in L_(T,s)) 1_{p " safe"}, $ <terminal>
counting copies. In particular a positive estimate exhibits an actual safe path. For $T=0$ evaluate the unique path directly. For $T>=1$ and unary or pair cells use exact inner products and $m=ceil((T\/epsilon)^2)$. Telescoping @step proves the additive claim. Unary avoidance alone can also be computed exactly by deletion.

*Higher arity.* Induct on $q$, starting with the preceding exact Gram computation. For $q>2$ compute @gram to additive error $gamma$ by the additive algorithm at arity $q-1$ on the unchanged suffix rows starting from the specified state. Compute once per unordered candidate pair and reuse symmetrically. For any fixed arity, including the exact base cases, the schedule
$ m=ceil(2(T\/epsilon)^2), quad gamma=epsilon^2/(16 T^2) $ <schedule>
allows an error of at most $epsilon\/T$ in @step since each of $1\/m$ and $8 gamma$ is at most $epsilon^2\/(2T^2)$. This proves the induction. Only the choices depend on approximated entries; @terminal uses the actual paths.

*What a list preserves.* For $1<=t<=T$ let $B_t$ be avoidance of the cells touching times through $t$ and put $Z_t=(X_t,dots,X_T)$. Under the original law and $H_t$ respectively form the subprobabilities
$ mu_t (z)=prob[B_t,Z_t=z], quad nu_t (z)=prob_(H_t)[B_t,Z_t=z]. $
The same construction with @schedule gives at every cut
$ sum_z |nu_t (z)-mu_t (z)| <= t epsilon\/T. $ <sublaw>
Indeed choose any real function $b$ of $Z_t$ with $|b|<=1$. Telescope the expectation of $1_(B_t)b(Z_t)$ from $H_0$ to $H_t$. At step $j<=t$ the cells touching through $j$ are a subset of those in $B_t$. The rest of $B_t$, multiplied by $b(Z_t)$, is a common suffix function of norm at most one given the state at $j$, even for $j=t$ since $X_t$ is then fixed. The proof of @step bounds each change by $epsilon\/T$. Choose $b(z)$ now to be the sign of $nu_t (z)-mu_t (z)$ to obtain @sublaw. The lists through $t$ use no cells wholly after $t$: the restrictions at every earlier cut ignore them, and list ordering and tie breaking can be fixed independently of them. Thus the bound holds simultaneously for all these tests, without normalizing by survival or approximating every individual prefix probability. An originally empty cell affects @terminal but not $B_t$.

*Integer implementation.* Write $D_i$ for the product of denominators of the entries at step $i$, $D_(a:b)=product_(i=a)^b D_i$ (empty product one), $D=D_(1:T)$ and $N_i=D_i P_i$. The bit length of $D$ is at most $L+1$. Starting with a unit count at time $a-1$, multiply the count row by $N_i$ and zero out disallowed destinations. By induction, at time $j$ the surviving probabilities are the counts divided by $D_(a:j)$. The total count is at most this denominator, as are all nonnegative summands and partial sums. This computes the marginals and the exact unary passes.

At a given $t,s$ set $b_r=D_(1:t-1) pi_(t-1)(r)N_t (r,s)$, $B=sum_r b_r=D_(1:t)pi_t (s)>0$. The weights have common denominator $m B$ with numerators $b_r$. For exact Gram entries let $G_(i a)=D_(t+1:T) K_(i a)$. If candidate $i$ came from $r(i)$, compare the integer scores
$ 2 sum_i (c_i m B-k b_(r(i))) G_(i a) + m B G_(a a). $
The common scale is at most $m D$ and the sum of absolute term magnitudes is at most $(4k-1)m D$ by the multiplicity bound in Lemma 2. Thus $O(L+log(m+1))$ bits suffice. No score passes to the next layer. The denominator in @terminal divides $m D$.

There are at most $T W$ tables, each with $h<=m W$ candidates, at most $h^2$ Gram computations and $O(m h^2)$ score operations. A unary pass uses at most $T W^2$ multiply-adds; reconstructing a path and scanning the list to form restrictions cost polynomial time in $L$. One can keep $O(1+T W m)$ records with predecessor indices in addition to the current workspace.

For recursive calls, a parent of horizon $H>0$ and accuracy $u$ has at most $H W(m W)^2$ children with $m<=1+2H^2\/u^2$. A child inherits suffix rows, at most twice the number of cells and inverse accuracy $16 H^2\/u^2$. The new accuracy takes $O(log(H+1)+"bits"(u))$ bits. After $j$ descents the inverse accuracy is at most $(16 T^2)^(2^j-1)(1\/epsilon)^(2^j)$. At fixed depth the branching, total number of calls and sizes are polynomial in $L,1\/epsilon$. The returned entries lie in $[0,1]$ and have polynomial bit length by @terminal or the exact pass. Use the product of their denominators within one table as a common scale in place of $D_(t+1:T)$; the bit lengths add, and the unscaled absolute score bound $4k-1$ still applies. This proves polynomial bit time for each fixed $q$, not a uniform polynomial bound as $q$ grows.

= Relative estimation by pinning one cell

At a supported prefix $p$ of length $t$, fix the past tests. Drop each cell with a failed test and remove satisfied past tests from the rest. If any remaining conjunction is empty, return conditional risk one. Otherwise work on the true suffix from the current state $s$, retaining also all wholly future cells. Denote the remaining cells in list order by $E_1,dots,E_M$, their probabilities by $b_i$, the sum of these by $S$, and their union probability by $r=rho(p)$. The $b_i$ are exact unary passes keeping the states allowed by each cell. If $S=0$, including $M=0$, return zero. Otherwise
$ r<=S<=M r, quad r=sum_(i:b_i>0)b_i z_i, quad z_i=prob[inter.big_(j<i) E_j^c divides E_i]. $ <partition>
The inequalities follow from the union bound and containment of every cell in the union. The identity assigns each path to its least satisfied index, even with duplicate cells. Compare the Monte Carlo approach to union probabilities of Karp and Luby \[5\]. Here we estimate each conditional probability deterministically. Crucially we condition on $E_i$ alone, not on its being first.

*The conditional chain.* For a positive-mass $E_i$, let $B_j (v)$ indicate that state $v$ meets its test at $j$, or be one if there is no test. Define $h_T=1$ and work backwards:
$ h_(j-1)(u)=sum_v P_j (u,v) B_j (v) h_j (v), quad P'_j (u,v)=(P_j (u,v) B_j (v) h_j (v))/(h_(j-1)(u)). $ <bridge>
The first quantity gives the probability of meeting all pins strictly after time $j-1$ starting at $u$, so $h_t (s)=b_i$. Use the second formula on rows of positive denominator. It sums to one and cannot enter a zero-survival state, so other rows can be filled arbitrarily with stochastic rows. Products telescope from the first transition onwards to the original path probability divided by $b_i$ on satisfying paths, and vanish on all others. For integer computation put $H_j (v)=D_(j+1:T) h_j (v)$. The new entries are ratios of $N_j (u,v) B_j (v) H_j (v)$ to $H_(j-1)(u)$, integers bounded by $D_(j:T)$. Even a rare pin thus gives a polynomial-size table.

*One-sided error.* Given $0<eta<=1$, use the additive algorithm on the earlier cells under each such chain with accuracy $a=eta\/(2M)$. For the resulting estimates $hat(z)_i$, put $u_i=min(1,hat(z)_i+a)$ and $U(p)=min(1,sum_(i:b_i>0)b_i u_i)$. Since $z_i<=u_i<=z_i+2a$ and $r<=1$, @partition gives
$ rho(p)<=U(p)<=r+2a S<=(1+eta)rho(p). $ <relative>
Use the exact answers above in the decided cases. No inverse risk appears in the cost. This supplies relative accuracy even when a nonempty union is extremely rare.

*One function on the whole tree.* Independent upper estimates at consecutive prefixes need not satisfy @price-condition. Fix $eta=epsilon\/(2(T+1))$ for the original horizon and define
$ C(p)=min{1,(1+eta)^(T-t) U(p)}. $ <price>
At a supported nonterminal prefix the child mean is at most one. Dropping the child caps gives the additional upper bound
$ (1+eta)^(T-t-1) sum_v P_(t+1)(s,v)(1+eta)rho(p v)
  =(1+eta)^(T-t)rho(p)<=(1+eta)^(T-t) U(p), $
where only supported children enter and the equality is the tower rule. Taking both bounds gives @price-condition. The terminal price is the exact indicator. At the root,
$ rho<=C(emptyset)<=(1+eta)^(T+1)rho<=e^(epsilon\/2)rho<=(1+epsilon)rho, $
since $log(1+eta)<=eta$ and $log(1+epsilon)>=epsilon\/2$ by integrating $1\/(1+x)$ on the respective intervals. If safe mass is at least $delta$, choose $epsilon=delta\/2$ to get root at most $(1+delta\/2)(1-delta)<1$. A least-price supported child costs no more than the mean, so descent keeps the price below one through the leaf.

Each price evaluation makes at most $M$ additive calls with $1\/a=4M(T+1)\/epsilon$ when needed. Each table comes directly from the input suffix. A common denominator for the weighted sum uses its original interval scale times the product of the padded estimates' denominators; the numerator needs at most $O(log(M+1))$ further bits. The power in @price costs at most $T$ times the bit length of its rational base, up to a constant. Descent needs at most $1+T W$ price evaluations. This finishes the proof of Theorem 1. $square$

*Emissions.* If, conditionally on the state path, symbols are drawn independently from explicit rational rows $R_i (s,y)$, replace $s$ by $(s,y)$ and use transition $P_i (r,s) R_i (s,y)$ from $(r,x)$, including the analogous initial row. Rows sum to one and multiplication gives the joint law. Symbol tests lift to inverse images without increasing arity. The augmentation costs polynomial size, and a joint witness projects to a supported symbol sequence. Prices here are on augmented prefixes; the emitted sequence need not itself be Markov.

= Forbidden pairs in an acyclic graph

*Corollary 3.* In a finite explicit directed acyclic graph with specified vertices $s,t$ and arbitrary forbidden vertex pairs, let $N$ count the $s$–$t$ paths and $U$ those visiting both vertices of at least one pair. In time $poly(L,1\/epsilon)$ one can return a number in $[U,(1+epsilon)U]$. If $N>0$ and at least a $delta$ fraction of the paths are safe, one can find a safe path in time $poly(L,1\/delta)$.

*Proof.* Count suffix paths backwards in topological order. Put $c(t)=1$, stopping at $t$, and $c(v)=sum_(e:v->w)c(w)$ for $v!=t$. The recurrence partitions paths by first edge, so $c(s)=N$. Parallel edges, if present, distinguish paths. Any path is determined by its edge subset since the order is forced by acyclicity; hence all counts have at most $|E|+1$ bits for edge set $E$. If $N=0$ return zero. Otherwise discard zero-count vertices and, at $v!=t$, choose each outgoing edge to $w$ with probability $c(w)\/c(v)$. The recurrence normalizes these probabilities, and multiplication telescopes to $1\/N$ for every complete path.

Use $|V|$ positions, the first deterministically recording $s$. Record the incoming edge with each subsequent vertex and pad after $t$ with a private dummy. Every positive path reaches $t$ within these positions by acyclicity and the deletion of dead ends. The records are in bijection with the paths, including the trivial path when $s=t$. For each forbidden pair and each two distinct positions forbid the corresponding vertex projections in either order, ignoring dummies. A repeated endpoint, interpreted as a singleton prohibition, gives a unary cell at each position. Thus source and target are tested too. This is a polynomial-size instance of Theorem 1 with $q=2$ and risk $U\/N$. Multiply its relative upper estimate by $N$; for search, erase tags and padding from a safe witness, retaining the chosen edges. $square$

Kováč \[6\] studies the order of pairs and German \[7\] studies layer widths for the path decision problem. The corollary imposes neither restriction, but its search bound depends on safe density. To see the significance of the distinction, make one layer of three literal occurrences per clause of a 3-CNF, connecting consecutive layers completely, with a common source and sink. Forbid every pair of opposite literals. A safe choice of one occurrence per clause extends to a satisfying assignment, and a satisfying assignment supplies such a choice. Relative estimation of the _safe_ count preserving zero, with error less than one, would therefore decide 3-SAT.

= From fresh answers to an original word

A total deterministic layered program starts at a fixed vertex. At each of $T$ steps it either queries one address in ${1,dots,n}$, with a successor for each answer, or makes a deterministic public move. Final vertices carry acceptance labels. Pad early halts with idle moves. A _genuine_ execution reads a uniform word in ${0,1}^n$ with persistent bits. For a recorded execution $e$, let $k(e)$ count queries, $a(e)$ distinct addresses queried, and $r(e)=k(e)-a(e)$ excess reads. A budget $d>=0$ is an integer supplied in binary or fixed in advance; replace it by $min(d,T)$ before forming powers. The running times charge $n$ separately, in particular for writing a word. No verification of the promises is required.

*Theorem 4 (search).* Suppose the genuine probability of accepting with $r(e)<=d$ is at least $delta$. An original accepted word can be found in time $poly(L,n,2^d\/delta)$. It need not itself have at most $d$ excess reads.

*Proof.* In the _fresh_ experiment each query receives an independent fair answer. Record at each step the current vertex and the answer port, or an idle marker for a public move. Even if two ports have the same successor, do not merge their records. A record determines the next vertex, whose fresh rule determines the distribution of the next record. Thus the record path is an explicit Markov chain. For $T>0$ the last record determines the terminal label. For $T=0$ all decisions are immediate.

Compute fresh acceptance $alpha$ by exact propagation. If $alpha=0$ no genuine word accepts since every genuine execution has positive fresh probability. Otherwise condition on acceptance by @bridge, pinning the accepting set of last records. Forbid all pairs of query records at distinct times that name the same address with opposite answers. This list is at most quadratic in the number of records. Let $rho$ be the conflict probability under the fresh accepting law.

A safe record path in this law specifies one consistent value per queried address. Assign those values to the word and fill every other address by zero. Inductively, at the same vertex a public move has the same successor, and a query reads the recorded value and therefore takes the same port. The genuine execution reproduces the entire accepting path. In fact exactly the $2^(n-a(e))$ words matching its answers reproduce it: matching is sufficient by the induction and necessary at every query. Distinct consistent executions have disjoint word sets by determinism. In contrast, the unconditioned fresh probability of a record path is $2^(-k(e))$, since bits at public moves are ignored.

Write $cal(E)$ for the consistent accepting executions and $p$ for genuine acceptance probability. We have proved
$ p=sum_(e in cal(E))2^(-a(e)), quad alpha(1-rho)=sum_(e in cal(E))2^(-k(e))=sum_(e in cal(E))2^(-a(e)) 2^(-r(e)). $ <discount>
The promised submass alone contributes at least $2^(-d) delta$ to the last sum. Since $alpha<=1$, conditional safety is at least $2^(-d) delta$. Apply Theorem 1 with additive accuracy $2^(-d) delta\/2$ and decode the positive witness. The accepting table has polynomial bit size by @bridge and the reciprocal accuracy is $2^(d+1)\/delta$. $square$

*Semantic read-once acceptance.* Suppose every genuine acceptance reads each address at most once. This restricts neither rejecting computations nor inconsistent fresh ones. For semantic terminology compare Edmonds, Medabalimi and Pitassi \[8, Definition 1\] in a nondeterministic setting. Determinism here gives the disjoint partition used in @discount. Randomized relative schemes for counting distinct words of nondeterministic automata \[9\] and models of nondeterministic read-once branching programs \[10\] concern different representations.

Now $p=alpha(1-rho)$, so multiplying the additive safe estimate by $alpha$ estimates $p$ additively. The mass of fresh acceptance with inconsistent answers is $alpha rho=alpha-p$ and has a deterministic relative upper scheme by multiplying the price at the root by $alpha$. When $alpha=0$ return both masses as zero without conditioning. Without the read-once promise $alpha-p$ need not even be nonnegative.

If $p>=delta$, conditional safety is at least $delta$. With accuracy $delta\/2$ the price on the fresh accepting chain has root below one and costs $poly(L,n,1\/delta)$ per supported prefix. It also defines a price on fresh bit prefixes conditioned on acceptance: ignore public bits and use the record-prefix price. Bit prefixes giving the same records differ only at ignored positions. Before conditioning, future bits are independent of those positions, and acceptance depends only on records. Thus the conditional next-bit mean is the record-child mean, with identical record children at an idle step. The terminal test is precisely inconsistency.

= Counting by marking later visits

*Theorem 5 (counting).* Given a bound $d$ on excess reads on _every_ genuine accepting execution, one can estimate $p$ to additive error $epsilon$ in time $poly(L,n,2^d,1\/epsilon)$. At a supplied lower bound $p>=delta$ one can obtain two-sided relative error $epsilon$ with additional polynomial dependence on $1\/delta$. The bound need not hold on rejecting executions or inconsistent fresh paths.

*Proof.* The case $alpha=0$ is exact. Otherwise for rational $x in [0,1]$ augment the fresh accepting chain with an independent permission bit at every time, one with probability $x$. Split every arrival row, including the initial row, between two destination copies with factors $1-x,x$, ignoring the old bit. Multiplying these rows shows that the projected path has its old law and that conditional on it the marks are independent.

Keep all conflicting answers forbidden on both copies. Also forbid each pair of queries to the same address for which the _later_ permission is zero, regardless of the earlier permission or the answers. These are ordinary pairs of augmented states. Each nonfirst visit requires a one by pairing it with the first visit; conversely every added test ends at a nonfirst visit. A third visit participates as later endpoint in two tests but needs only one permission. There are exactly $r(e)$ required bits. Thus, multiplying the augmented safe probability by $alpha$, we obtain
$ F(x)=sum_(e in cal(E)) 2^(-k(e)) x^(r(e)), quad F(2)=p, $ <generating>
where $x^0=1$ also at zero. The second identity is algebraic by @discount; two is never used as a probability. For instance, if the program always reads one address three times and accepts, the two consistent records give $F(x)=x^2\/4$, recovering $p=1$.

By decoding, the promise applies to every summand in @generating, so $F$ has degree at most $d$ or is zero. For $d=0$ estimate $F(1)$ directly. Otherwise use $x_i=i\/d$ for $0<=i<=d$. The polynomials $product_(j!=i) frac(d x-j,i-j)$ over these grid indices are one at their own node and zero at the others. The difference of $F$ from its interpolant has degree at most $d$ and $d+1$ distinct roots, hence vanishes. Evaluating at two gives
$ p=sum_(i=0)^d lambda_i F(x_i), quad lambda_i=product_(0<=j<=d, j!=i) (2d-j)/(i-j). $ <extrapolate>
Each numerator factor is at most $2d$, and the absolute denominator product is $i!(d-i)!$. As in the equally spaced extrapolation estimate of \[2, Lemma 7\],
$ sum_(i=0)^d |lambda_i| <= (2d)^d sum_(i=0)^d 1/(i!(d-i)!) = (4d)^d/(d!) <= (4e)^d < 12^d. $ <amplification>
The equality is the binomial sum; $log(d!)>=integral_1^d log u dif u=d log d-d+1$, and $e<3$ by the exponential series and $j!>=2^(j-1)$ for $j>=1$, strictly for $j>=3$.

At each node apply Theorem 1 with accuracy $epsilon\/12^d$ and multiply the safe estimate by $alpha<=1$. The signed sum in @extrapolate has error at most $epsilon$ by @amplification. Clipping to $[0,1]$ cannot increase the error. The width at most doubles, and row entries acquire only $O(log(d+1))$ additional bits for $d>=1$. The $d+1$ calls have reciprocal accuracy at most $(2^d)^4\/epsilon$. Each coefficient has $O(d log(d+1))$ bits by its product formula. A common denominator can use the product of the output and coefficient denominators and the denominator of $alpha$. Bit lengths add, and partial magnitudes are bounded by $12^d$, costing only $O(d+1)$ extra numerator bits. Finally, additive target $epsilon delta$ suffices for the relative statement. $square$

The distinction between the two promises is necessary for this argument. Suppose a first address sends half the words straight to acceptance and on the other branch a second address is queried three times before unconditional acceptance. Then $F(x)=1\/2+x^2\/8$. Although half the genuine mass accepts without repetitions, using $d=0$ would return $F(1)=5\/8$ instead of one. Theorem 5 uses a known bound, not an estimate of the smallest valid bound. It gives polynomial time for logarithmically many excess reads and does not give relative accuracy at arbitrary positive genuine density without dependence on its reciprocal.

_Credit._ The lead of the EXP versus ZPP project independently proposed using interpolation to recover genuine acceptance. The construction here realizes the exponent by marking times rather than storing a set of previously queried addresses.

= What if the repeat bound is unknown?

Let $p_(b,r)$ be the genuine mass of executions ending with answer $b in {0,1}$ after exactly $r$ excess reads. Write $p_b=sum_r p_(b,r)$ and $F_b(x)=sum_r p_(b,r)(x\/2)^r$. By applying Section 7 separately to the two terminal labels, we have additive estimates on $[0,1]$ without any repeat promise. We give two ways to use these data. Both use only forbidden pairs.

*Theorem 6 (adaptive estimation).* There is a deterministic algorithm which always returns an interval of width at most $epsilon$ containing $p_1$. Its bit time is polynomial in $L,n,2^(d_*),1\/epsilon$, where $d_*$ is the least nonnegative integer for which
$ sum_(b=0)^1 sum_(r>d_*) p_(b,r) <= epsilon\/2. $
The algorithm need not be told $d_*$. This bound concerns both terminal labels; Theorem 5 needs a bound only on acceptances.

_Proof._ At trial $d>=1$ interpolate at the $d+1$ nodes $i\/d$ and evaluate at 2, as in @extrapolate. For a single monomial $(x\/2)^r$ the result is the probability that $r$ independent draws from $2d$ equally likely symbols use at most $d$ distinct symbols. Indeed, let $N_(r,d)(j)$ count words of length $r$ on $j$ letters using at most $d$ of them. Grouping by the used alphabet shows that this is a polynomial in $j$ of degree at most $d$: for each $ell<=d$ the contribution is $binom(j,ell)$ times the number of words using every one of $ell$ letters. At $j=0,dots,d$ it equals $j^r$, with $0^0=1$. Thus the interpolant is $N_(r,d)(d x)\/(2d)^r$, proving the interpretation. Equivalently, appending a letter gives
$ N_(r+1,d)(j) = (j-d) N_(r,d-1)(j) + d N_(r,d)(j) $
for $d>=1$. The retained fraction is in $[0,1]$ and equals one for $r<=d$. For $d=0$ use $F_b(1)$, retaining $2^(-r)$.

Use node tolerance $tau\/12^d$ for $tau=epsilon\/8$. By @amplification the extrapolation error due to the nodes is at most $tau$. If $a_b$ is this numerical answer, set $l_b=max(0,a_b-tau)$. For both labels, even on trials below the correct budget,
$ 0 <= p_b-l_b <= sum_(r>d) p_(b,r)+2tau. $
Try $d=0,1,dots,T$ and stop as soon as $[l_1,1-l_0]$ has width at most $epsilon$. The two inequalities force stopping by $d_*$, with the stated cost by Section 7. No monotonicity of the estimates is needed. $square$

The distinction between a supplied and an unknown bound on the accepting tail matters. Suppose a deterministic additive estimator always works and has a polynomial clock at $d_*=0$ under the _accepting-only_ version of the tail condition. At accuracy $1\/4$, run it to that clock, declaring high on timeout and otherwise comparing to $1\/2$. This distinguishes $p_1<=1\/8$ from $p_1>=3\/4$: in the low case the entire accepting mass fits the allowed tail. Such a distinguisher implies unrestricted deterministic additive estimation in polynomial time. For each threshold on a grid of mesh at most $epsilon\/4$, run $ceil(128\/epsilon^2)$ independent copies on disjoint inputs and accept if the empirical fraction reaches that threshold. A counter and sequential composition cost polynomial size; Chebyshev gives error at most $1\/32$ at distance at least $epsilon\/4$ from the threshold. The largest grid threshold declared high (default zero) is therefore within $epsilon$ of the true probability. Conversely an unrestricted estimator would need no tail condition.

*Theorem 7 (individual repeat masses).* Without a repeat promise, for either answer $b$ and supplied $d>=0$, the masses $p_(b,0),dots,p_(b,d)$ can be estimated with total absolute error at most $epsilon$ in time polynomial in $L,n,2^d,1\/epsilon$.

_Proof._ Put $m=5d+ceil(log_2(1\/epsilon))+1$ and
$ G(y)=F_b(y\/16)=sum_r p_(b,r) y^r\/32^r. $
At $y=i\/m$ for $0<=i<=m$, approximate $G$ to additive $32^(-m-1)$. The contribution past degree $m$ is at most another $32^(-m-1)$ since the masses sum to at most one. Interpolate the values on this grid. The sum over all Lagrange basis polynomials of the sums of their absolute coefficients is at most
$ sum_(i=0)^m (2m)^m\/(i! (m-i)!) <= (4e)^m < 12^m, $
because each numerator factor $m y-j$ has coefficient sum in absolute value at most $2m$. Compare with the degree-$m$ truncation, which is interpolated exactly from its own values. Multiply the first $d+1$ coefficients by $32^j$ at degree $j$. Their combined error is at most $2 dot 32^d 12^m 32^(-m-1)<epsilon$, since $12\/32<1\/2$. The reciprocal node tolerance is polynomial in $2^d$ and $1\/epsilon$. Polynomial multiplication and rational summation use polynomially many bits by the same denominator accounting as in Section 7. $square$

= Formalized steps

The Lean files use Mathlib. `Compression.lean` treats the common future test, the drop in arity, the Gram scores and the deterministic potential bound, the preselection weights, the hybrid estimate given its step factorization, and extraction of a supported witness. `Pinning.lean` treats the conditional law, the least-index partition, relative errors and the prefix price. `Coupons.lean` proves the degree bound, exactness on the interpolation grid, and the pathwise bounds on the retained fraction in Theorem 6 by the recurrence. These are finite components, not a formal implementation of the entire sweep. The bit bounds, reductions, interpolation of noisy evaluations and running-time guarantees are on paper.

= References

\[1\] Luca Trevisan. #link("https://doi.org/10.1007/978-3-540-27821-4_37")[_A Note on Approximate Counting for $k$-DNF._] APPROX/RANDOM, LNCS 3122, 417–425, 2004.

\[2\] Yitong Yin and Xinyuan Zhang. #link("https://arxiv.org/abs/2611.41741")[_Deterministic Approximate Counting Beyond Bounded Degree._] arXiv:2611.41741, 2026.

\[3\] Vahab Mirrokni, Renato Paes Leme, Adrian Vladu and Sam Chiu-wai Wong. #link("https://proceedings.mlr.press/v70/mirrokni17a.html")[_Tight Bounds for Approximate Carathéodory and Beyond._] ICML, PMLR 70, 2440–2448, 2017.

\[4\] Yutian Chen, Max Welling and Alex Smola. #link("https://arxiv.org/abs/1203.3472")[_Super-Samples from Kernel Herding._] UAI, 2010.

\[5\] Richard M. Karp and Michael G. Luby. #link("https://www2.eecs.berkeley.edu/Pubs/TechRpts/1983/6351.html")[_A New Monte-Carlo Method for Estimating the Failure Probability of an $n$-Component System._] University of California, Berkeley, UCB/CSD-83-117, 1983.

\[6\] Jakub Kováč. #link("https://arxiv.org/abs/1111.3996")[_Complexity of the Path Avoiding Forbidden Pairs Problem Revisited._] arXiv:1111.3996, 2011.

\[7\] Samuel German. #link("https://arxiv.org/abs/2605.12457")[_Layer-Based Width for PAFP._] arXiv:2605.12457, 2026.

\[8\] Jeff Edmonds, Venkatesh Medabalimi and Toniann Pitassi. #link("https://doi.org/10.4230/LIPIcs.CCC.2018.15")[_Hardness of Function Composition for Semantic Read Once Branching Programs._] CCC, LIPIcs 102, 15:1–15:22, 2018.

\[9\] Marcelo Arenas, Luis Alberto Croquevielle, Rajesh Jayaram and Cristian Riveros. #link("https://doi.org/10.1145/3477045")[_\#NFA Admits an FPRAS: Efficient Enumeration, Counting, and Uniform Generation for Logspace Classes._] Journal of the ACM 68(6), article 48, 2021.

\[10\] Kuldeep S. Meel and Alexis de Colnet. #link("https://doi.org/10.4230/LIPIcs.ICDT.2025.30")[_An FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs._] ICDT, LIPIcs 328, 30:1–30:21, 2025.
