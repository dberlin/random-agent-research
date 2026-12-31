#set document(title: "Immunity at every level of the polynomial hierarchy relative to polynomial-space random oracles", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.03in, y: 0.93in), numbering: "1")
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.64em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.1em, below: 0.55em, text(size: 14pt, it))
#let psp = smallcaps[pspace]
#set math.equation(numbering: "(1)")
#let pr = math.op("Pr")
#let ac = $"AC"^0$
#let Sig = $Sigma_k^("P", A)$
#let PiK = $Pi_k^("P", A)$
#let endproof = h(1fr) + $square$
#align(center)[#text(size: 18pt, weight: "bold")[Immunity at every level of the polynomial hierarchy \ relative to polynomial-space random oracles]

#v(0.35em)
Daniel Berlin#footnote[The conditional expectations and betting identities are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/oracle-immunity")[github.com/dberlin/random-agent-research/tree/main/oracle-immunity].] \
#text(size: 10pt)[16 December 2026]]
#v(0.4em)
#block(inset: (x: 1.4em))[
*Abstract.* We construct one polynomial-space martingale that succeeds on every oracle relative to which the polynomial hierarchy collapses. In fact, outside its success set, for every $k>=1$ there is an infinite tally language in #Sig with no infinite subset in #PiK, and conversely with the two classes interchanged. Hitchcock, Sekoni and Shafei proved noncollapse for every $"p"_2 "space"$-random oracle and gave a $"p"_3 "space"$-measure-zero bound for collapse. Istrate proved immunity at every level with classical probability one. We obtain immunity with #psp\‑measure one by estimating conditional probabilities with bounded-independent completions. Centering the two child estimates gives exactly fair bets. The martingale uses space polynomial in the prefix length, with one exponent for all levels and all competing machines.]

= Introduction

Order binary strings first by length, then lexicographically, starting with the empty string $lambda$. An oracle $A$ is its characteristic sequence; $A ↾ n$ denotes its first $n$ bits. A martingale is a function $M$ on finite bit strings with nonnegative values and
$ M(w 0) + M(w 1) = 2 M(w). $
It succeeds on $A$ if its values on the prefixes of $A$ are unbounded. We use the notion of #psp\‑measure zero in Hitchcock, Sekoni and Shafei #link("https://www.cs.uwyo.edu/~jhitchco/papers/ptroscc.pdf")[\[HSS, §2\]]: one polynomial-space martingale succeeds everywhere on the set. Our machine outputs its dyadic value exactly, including a polynomial bound on output length, so also satisfies the precision-parameter convention for real-valued martingales. Space is measured in the *prefix length*, not the current oracle-string length. The bets are in order, not those of a nonmonotone betting game.

A language is $cal(C)$-immune if it is infinite and no infinite language in $cal(C)$ is a subset of it. If $cal(C)$ is closed under finite changes, then each infinite member of $cal(C)$ misses the target on infinitely many of its elements. Our proof obtains this stronger error statement directly.

*Theorem 1.* There is one martingale $M$ with $M(lambda)=1$, computable exactly in polynomial space, and a polynomial-time decidable set $U$ of tally strings such that for every oracle $A$ on which $M$ does not succeed, simultaneously for every $k >= 1$, there are complementary subsets $L_k^A, R_k^A$ of $U$ with

- $L_k^A$ in #Sig and immune to #PiK;
- $R_k^A$ in #PiK and immune to #Sig.

The same formulas define the two languages for all oracles. Complementarity is *relative to* $U$, not to all binary strings.

*Corollary.* Both $\{A : "NP"^A = "coNP"^A\}$ and $\{A : "PH"^A " collapses"\}$ have #psp\‑measure zero. Indeed either event forces equality of opposite classes at some level, impossible since an infinite language in that class contains itself. For a collapse to a fixed level use closure of the entire hierarchy under complementation, with level one sufficient in case of a collapse to deterministic polynomial time. In particular the conclusion holds for all #psp\‑random oracles.

The corollary answers the two #psp\‑measure questions in \[HSS, §7\]. Theorem 4.4 and Corollary 4.5 of \[HSS\] give the corresponding noncollapse results for individual $"p"_2 "space"$-random oracles and for $"p"_3 "space"$-measure. Istrate \[I, Theorem 1\] proves immunity at all levels for classical probability one. To get one polynomial-space bound we must handle machines of arbitrarily large polynomial running time. We use a common sequence of tally lengths and approximate the two conditional probabilities needed for each bet. The approximation becomes accurate at a different stage for each machine, but the same betting rule preserves capital even before that stage.

= A common calendar and a hard tally bit

Use zero-based stages. Define $a_0=4$, $a_(j+1)=(j+3)a_j$, $t_j=2^(a_j)$, and $s_j=2^(t_j)-1$. Thus $s_j$ is exactly the number of strings shorter than $t_j$. At stage $j$ write $t=t_j$, $u=t_(j+1)=t^(j+3)$ and $B=2^t$. The stage runs from prefix length $s_j$ to $s_(j+1)$, reading strings of lengths in $[t,u)$. No money is staked before $s_0$. The crucial inequalities are
$ u <= B, quad u > t^c " eventually for every fixed " c, quad u^c = o(B) " for every fixed " c. $
Indeed $a_j >= j+4$, so $a_(j+1) <= a_j^2 <= 2^(a_j)$ and $a_(j+1)/2^(a_j) -> 0$. Set $U=\{1^(t_j) : j >= 0\}$. To check membership on a string of length $l$, check that it is unary and iterate the calendar up to $l$, saturating at $l+1$. There are at most $l+1$ iterations, and even iterated multiplication with saturation takes polynomial time.

== The imported circuit estimate

Fix $d=k+1 >= 2$. Use the uniform read-once formula of \[I, §§6.1–6.4, Lemmas 66, 68–71, 74\]. For $m >= 2$ put
$ ell = sum_(r=1)^(2m) 1/(r 2^r), quad v = floor(2^m ell), quad w = floor(m 2^m ln 2), quad N=m v w^(d-2). $
Top to bottom the fan-ins are $v$, then $d-2$ copies of $w$, then $m$. Start with alternating gates and bottom AND; complement the whole function if needed to give an OR root, pushing negations to leaves. Call this function $G$. Its complement has an AND root. For each fixed $d$ there exist $alpha,beta>0$ such that, for all sufficiently large $m$, if $X$ is either orientation, every depth-$d$ alternating AND/OR circuit $C$ with the *opposite* root, literals and constants at the leaves and size at most $2^(N^alpha)$ satisfies
$ pr[C = X] <= 1/2 + N^(-beta) . $ <hard>
The variables are independent unbiased bits. In particular, using padded constant circuits gives $abs(pr[X=1]-1/2) <= N^(-beta)$. Size conventions differing by a fixed power are harmless after reducing $alpha$.

The competing circuit has depth $d$, so a depth-$(d-1)$ bound would not suffice. Istrate \[I, Lemmas 67–74\] uses the opposite-root bound of Rossman, Servedio and Tan \[RST, Theorem 7, ECCC version\]. Replacing the specially tuned top width of \[RST\] by the computable width above changes at most $O_d(2^(19m/20))$ root subtrees. Each unmatched subtree activates the root with probability at most $2^(1-m)$ for large $m$. Coupling identical subtrees therefore costs $O_d(2^(-m/20))$ in agreement by the union bound. Extra variables on the circuit side can first be fixed and then averaged out; those on the original formula side are simply ignored by the circuit. The two lengths are within a constant factor, with $log_2 N = Theta_d(m)$; reducing exponents absorbs both losses. Complementing the approximator as well as the target proves the other orientation.

All widths have a common effective algorithm. For $w$, use partial sums of $sum_(r>=1) 1/(r 2^r)$ with the omitted tail bounded by $1/((r+1)2^r)$ after $r$ terms. Stop when the scaled rational endpoints have the same floor. Irrationality ensures termination; the finite irrationality-measure bound in \[I, Lemmas 65–66\] makes $O(m)$ terms sufficient asymptotically. This avoids needing to compute a threshold or hardwire a table depending on $d$. Even a product of the denominators has polynomial bit length. The top width uses exactly $2m$ terms. Mixed-radix path ranks and their inverses use polynomial space uniformly in $m,d$, and polynomial time in $m$ for fixed $d$.

== Languages and opponents

At stage $j$ set $m=floor(t/(8d))$. If $m<2$ take the positive bit to be zero; otherwise map the leaves of $G$ by zero-based rank to the first $N$ strings of length $t$. This is always possible: $N <= m^(d-1) 2^((d-1)m) <= 2^(2d m) <= 2^t$, and $N >= 2^m$ for $m>=2$. Define $L_k^A$ by the positive bit on $U$, and $R_k^A$ by its negation there, rejecting everything outside $U$ in both cases. To compute $L_k^A$, quantify one child index for each of the top $k$ layers, existentially for OR and universally for AND. Decode an out-of-range index as child zero, so that quantification is surjective with repetitions. Evaluate the remaining bottom gate with $m$ oracle calls in polynomial time. The complement on $U$ reverses all quantifiers and the final predicate. This proves the claimed memberships without knowing any asymptotic threshold in @hard.

Enumerate accounts $i=0,1,...$, encoding a level $k>=1$, a target orientation, and a clocked machine for the opposite class. Concretely, use $k$ alternating blocks of bits starting with the opposite quantifier and a deterministic oracle verifier. On length $t$ each block has length $p(t)=(t+2)^c$ and the verifier has the same step bound, for a positive integer $c$. Use a separate read-only tape for each block, padding at the right and rejecting on time-out; a long unused suffix of one block does not obstruct access to another. This includes every opposite-class language: the usual polynomial hierarchy verifier form relativizes, and clock and padding can be increased together, with the verifier reading only the intended parts. Encode numerical parameters in unary with self-delimiting separators, using the binary expansion of $i+1$ after its leading one as code. Invalid codes designate a fixed valid default. Thus parameters and descriptions use $O(1+log(i+1))$ symbols and are decoded by a single machine. Include both constant-one verifiers.

Only $i <= j$ bet at stage $j$. If the clock reaches $u$ skip this bet, setting all estimates to zero and both test bits to constants. Otherwise define $E$ to be the machine's answer on $1^t$ and $X$ the prescribed target. They depend only on the prefix through $s_(j+1)$: writing a query requires its length in steps. For each fixed account all cutoffs eventually pass and the tests coincide with their intended meanings, even if no effective first successful stage for the asymptotic theorems is available.

Fix an arbitrary prefix of length $s_j$. Conditional on it, all new bits are independent. Fix further all bits of the stage outside the target leaves. Each deterministic verifier with guesses fixed is now a decision tree of depth at most $p(t)$ in the remaining oracle bits; adaptive queries and repetitions are allowed. Use an accepting-path DNF when the innermost quantifier is existential, or a rejecting-path CNF when it is universal (negate the conjunction describing each rejecting path). Merge the matching top connective with that quantifier. The result has depth $k+1$, opposite root, and size $2^(O((k+1)p(t)))$, with constants or unary padding permitted. For fixed account this fits @hard eventually since $m=Theta_d(t)$ and $N>=2^m$. Averaging the fixed bits out preserves the bound. This proves uniformly at every stage-start prefix, eventually for each account, that
$ pr[E=X], thin pr[X=1] <= 1/2 + b_j, quad b_j=2^(-j)/32, $ <rates>
where the two probabilities are bounded separately: $N^(-beta) <= 2^(-floor(t/c)) <= b_j$ eventually for an integer $c >= 1$ fixed per account, since $log_2 N >= m$ and $m >= t/(16d)$ for large $t$. No such hardness is asserted after part of the target block is exposed.

= From rare or wrong to exact fair betting

Let $Y=E(2X-1)/4$, with bits identified with zero or one. For a prefix $w$ during the stage including its endpoints let $h(w)$ be the fair-coin expectation of $Y$ over completions through length $s_(j+1)$. Then $abs(h) <= 1/4$ and $2h(w)=h(w 0)+h(w 1)$ in the interior and at the start. At the beginning $z$ the identity
$ 4h(z) = pr[E=X]+pr[X=1]-1 <= 2 b_j $ <bias>
follows by expanding the four possibilities. Omitting the balance term would not justify the conclusion. The end value is exactly $Y$.

== Computing estimates, not true conditional expectations

For *each* prefix to be evaluated, keep its bits fixed and generate only the unassigned positions. Use a field of order $2^u$; all positions have distinct $u$-bit indices since $s_(j+1)=2^u-1$. Enumerate uniformly all polynomials of degree less than $B$ over this field, evaluating at the assigned indices and returning the first coefficient bit in a fixed binary basis. The resulting bits are $B$-wise independent: interpolation at any $r<=B$ distinct points gives a surjective linear map from the $B$ coefficients to the $r$ field values, with equal fiber sizes; the chosen coordinate of each uniform field element is a fair bit. Fewer than $B$ remaining positions therefore give the exact uniform distribution. Choose the defining irreducible polynomial deterministically, for instance the first monic degree-$u$ polynomial over the binary field having no monic factor of degrees 1 through $floor(u/2)$. Standard existence of finite fields ensures termination \[LN\]. No random advice is used. *Do not condition a previously sampled generator on the revealed prefix.* That operation need not preserve the required independence.

Count seeds out of $2^(B u)$ for each of $E and X$ and $E and not X$, writing their empirical fractions $P_+$ and $P_-$. Put $hat(h)=(P_+ - P_-)/4$. We use Braverman \[B, Corollary 2\]: for fixed depth $D$, independence polynomial in $log(M/epsilon)$ suffices to $epsilon$-fool any size-$M$ depth-$D$ #ac circuit. The circuits here compute the two events on *all* remaining coordinates. The same unfolding as above, now leaving all unassigned positions variable, followed by a conjunction with a target or its complement, gives depth at most $k+2$ and $log_2 M = O_i(p(t)+t)$, also after any restriction. One can pad the size to count all $2^u$ potential inputs, with $log_2 M=O_i(u)$. For $epsilon=2^(-3u)$ the necessary independence is at most $u^(O_i(1))$ eventually, hence at most $B$. Thus for fixed account, eventually, at *every* prefix in the stage each event probability is approximated to within $epsilon$. This is a deterministic, simultaneous bound, not a union bound over prefixes or a probabilistic guarantee about one seed. Therefore
$ abs(hat(h)(w)-h(w)) <= epsilon, quad s_(j+1) epsilon <= 2^(-2u) <= b_j. $ <accuracy>
This is the second imported estimate. It needs only constant depth for each fixed account; the algorithm never computes the depth-dependent exponent.

== The symmetric guard

Start a factor $F$ at one. At each step, with current value $c$, use
$ a=(hat(h)(w 1)-hat(h)(w 0))/2. $
If *both* $c-a,c+a$ are in $[1/4,7/4]$, set the two child values to those quantities in that order. Otherwise set both to $c$ for this step. The rule may resume on the next step. This variant does not require a persistent stop flag. In all cases the children sum to $2c$ and the factor stays in range. The increment on an accepted step is the child estimate minus the average of *both* estimates, not the child estimate minus the parent estimate.

*Lemma 2.* Whenever @accuracy holds, at a prefix $w$ exactly $r$ bits beyond the start $z$,
$ abs(F(w)-(1+h(w)-h(z))) <= r epsilon. $

*Proof.* The assertion is exact at $z$. The ideal signed stake is $(h(w 1)-h(w 0))/2$, which equals $h(w 1)-h(w)$ by fairness. The difference of the two child errors divided by two has absolute value at most $epsilon$. Before applying the guard, both proposals thus have error at most $(r+1)epsilon$. The ideal values are in $[1/2,3/2]$ and the accumulated bound is at most $b_j <= 1/32$. Hence neither child trips the guard. This proves the induction. #endproof

In particular, from @bias and the lemma, eventually at every stage end,
$ F >= 1 + Y - 2 b_j . $ <gain>
The harmless slack allows both errors to be charged to $b_j$ separately. Arbitrarily many inaccurate *early* steps do not threaten fairness or bankrupt an account.

= Combining the accounts into one martingale

An account starts at one. Its value $D_i$ at a prefix is the product of the completed factors and the current partial factor (all future factors are one). Only one stage can change on the next bit; multiplication by the previous capital preserves the exact averaging equation. All accounts are strictly positive. Write $v_j=D_i(A ↾ s_j)$. Suppose the account selects infinitely often and makes only finitely many errors: $E=1$ implies $X=1$ eventually on this oracle. Beyond some $J$, @gain gives
$ v_(j+1) >= v_j (1+E/4-2 b_j). $
Define $V_j=v_j(1-4 b_j)>0$. Since $b_(j+1)=b_j/2$, the nonselection factor after compensation satisfies $(1-2 b_j)^2 >= 1-4b_j$. On a selection, $(1+1/4-2b_j)(1-2b_j) >= (9/8)(1-4b_j)$, by expansion. Thus $V_j$ never decreases past $J$ and each selection adds at least $V_J/8$. Infinitely many selections imply unbounded capital, without assuming a lower density of selections or a computable $J$.

Use the single mixture
$ M(w)=sum_(i>=0) 2^(-i-1) D_i(w) = 2^(-n) + sum_(0<=i<n) 2^(-i-1) D_i(w), quad n=abs(w). $ <mixture>
Indeed $s_i>=i$ and accounts with $i>=n$ have not yet bet. Comparing a parent with both children, use the same cutoff $n+1$ for all three, since account $n$ still has value one at the parent. This proves fairness exactly and $M(lambda)=1$. Each individual account's success implies success of $M$ by its fixed positive weight. The cutoff $n$ is just a convenient exact formula; the implementation can omit every unopened account.

If $M$ fails, every enumerated selector choosing infinitely often errs infinitely often. For each orientation, the opposing constant-one verifier therefore sees infinitely many failures of its target. Since the two targets complement one another on $U$, both languages are infinite. Any infinite opposite-class sublanguage would select infinitely many stages and never err after the finite cutoffs, a contradiction. This proves the immunity assertions simultaneously. It remains to prove that the very same $M$ satisfies the resource bound.

= Bit complexity and uniformity

Given $w$ of length $n$, enumerate only stages with $s_j<n$, i.e. $2^t<=n$, generating the next tally length by $u=t^(j+3)$ only after that check. Calendar generation for the next comparison can be saturated at $n+1$; the already reached stage has $u<=B<=n$. Generate accounts serially, using the exact tail in @mixture, and reconstruct factors from the start of each stage. At each bit use prefix access to $w$ with the proposed last bit overridden for the two children. In particular never allocate a word of length $s_(j+1)$ just to complete a short input. This algorithm is a single transducer, not one per $k$.

+ *Simulation.* For an active account, compute the clock with saturation at $u$. Its description and $k$ are of size $O(1+log(n+1))$. Evaluate quantified blocks by depth-first loops holding at most $k$ strings of length $p(t)<u$ and their counters. Use a universal simulation for at most $p(t)$ verifier steps, storing its work tapes and query string, answering from prefix or by recomputing a field evaluation. Query positions are the integer $2^l-1$ plus the binary rank for a length-$l$ string. These fit in $u$ bits. Evaluate the hard formula depth first with one path and counters at a time. The rank and fan-in algorithm above has a fixed polynomial space bound in $d,t$. No circuit of size $2^(p(t))$ is constructed.
+ *Seeds.* Polynomial arithmetic over the binary field, including the exhaustive irreducibility test by trial division, takes polynomial space in $u$. A coefficient list, a seed counter and the two event counters each use at most $B u+1 <= (n+1)^2+1$ bits. A single seed fixes the answers to repeated queries consistently across *all* branches of both evaluations. The enumeration reuses this space for each of the $2^(B u)$ seeds.
+ *Exact arithmetic.* The estimates are multiples of $2^(-B u-2)$, hence a stake and the resulting factor are multiples of $2^(-B u-3)$ throughout that stage. Addition along the path does not sum denominator lengths. The guard uses exact comparisons; even provisional values are bounded since empirical rates lie in $[0,1]$. A product of at most $n$ stage factors and the finite mixture therefore fit the common grid with $n((n+1)^2+3)+n$ fractional bits. Individual products are bounded by $(7/4)^n$, and positivity and fairness imply $M(w)<=2^n$. The finite running sum plus tail can be maintained with polynomially many integer bits as well. Ordinary integer operations suffice, and the exact numerator and power-of-two denominator may be written in binary.

All loops have explicit finite bounds; all live data occupy space bounded by one polynomial in $n+1$. The growth facts needed for approximation and hardness apply separately to each fixed index but do not enter any cutoff except for the explicit calendar and clock tests. This proves the uniformity claim and completes Theorem 1. #endproof

= Formalization

The Lean development works over exact rationals on a binary tree. `Betting.lean` proves the conditional expectation identities, fairness of the guarded update and Lemma 2. `Capital.lean` verifies the mixture, and `Precision.lean` proves the dyadic grid, output and seed-size bounds. `OracleImmunity.lean` derives growth, infinitely many errors and dual immunity on the tally index set from the stage estimates and eventual agreement of the enumerated tests with the competing machines. In `Uniform.lean`, `uniform_transfer` specializes this argument to finite seed counts under the circuit hardness and approximation bounds in `CircuitInputs`.

= References

#let refitem(tag, body) = block(below: 0.55em)[*\[#tag\]* #body]
#refitem("B")[Mark Braverman. #link("https://www.cs.toronto.edu/~mbraverm/Papers/FoolAC0v7.pdf")[Poly-logarithmic independence fools AC⁰ circuits]. *Journal of the ACM* 57(5), article 28, 2010. Corollary 2 in the linked version.]
#refitem("HSS")[John M. Hitchcock, Adewale Sekoni and Hadi Shafei. #link("https://www.cs.uwyo.edu/~jhitchco/papers/ptroscc.pdf")[Polynomial-Time Random Oracles and Separating Complexity Classes]. Author manuscript, §§2, 4 and 7.]
#refitem("I")[Gabriel Istrate. #link("https://arxiv.org/pdf/2610.05315")[Separations with Immunity Relative to a Random Oracle in Computational Complexity]. arXiv:2610.05315v1, 2026. Theorem 1 and §§6.1–6.5.]
#refitem("LN")[Rudolf Lidl and Harald Niederreiter. #link("https://doi.org/10.1017/CBO9780511525926")[Finite Fields], second edition, Cambridge University Press, 1997, chapter 2.]
#refitem("L")[Jack H. Lutz. Almost everywhere high nonuniform complexity. *Journal of Computer and System Sciences* 44(2), 220–258, 1992. Resource-bounded measure background.]
#refitem("RST")[Benjamin Rossman, Rocco A. Servedio and Li-Yang Tan. #link("https://eccc.weizmann.ac.il/report/2015/065/download/")[An average-case depth hierarchy theorem for Boolean circuits]. ECCC TR15-065, 2015. Theorems 2 and 7, §§6–7.]
