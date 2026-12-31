#set document(title: "Adjacent certificate sizes characterize heuristic NP algorithms and one-way functions", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let ppt = math.upright("PPT")
#let np = math.upright("NP")
#let heu = math.upright("HeurBPP")
#let dist = math.upright("DistNP")
#let sat = math.upright("SAT")
#align(center)[#text(size: 19pt, weight: "bold")[Adjacent certificate sizes characterize\ heuristic NP algorithms and one-way functions]

Daniel Berlin#footnote[The certificate complexity bound under the hypotheses of Section 2 is formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/adjacent-budgets")[github.com/dberlin/random-agent-research/tree/main/adjacent-budgets].] \
16 December 2026]

*Abstract.* For every $epsilon>0$ we construct a polynomial-time Boolean family on $N$ bits with worst-case certificate complexity $K<=N^(1/2+epsilon)$. Consider randomized polynomial-time algorithms that find a certificate on a uniform input with inverse-polynomial probability at every sufficiently large length. At budget $K$ such an algorithm exists exactly when every NP problem under every polynomial-time samplable distribution admits a randomized heuristic scheme. At $K+1$ it exists exactly when infinitely-often one-way functions do not exist. Requiring success at just infinitely many lengths at $K+1$ characterizes the absence of ordinary one-way functions. At $K+2$ a deterministic algorithm succeeds on every input. Hirahara and Nanashima related the two average-case questions to approximation factors $ell/upright("polylog")(ell)$ and $O(ell)$ for minimum program length in agnostic learning, where $ell$ measures the advice needed for sampling. Here the two questions concern one fixed family and certificate budgets one coordinate apart.

= Introduction

How does the difficulty of finding a certificate change when we allow one more coordinate? For a circuit supplied as input, Blanc, Koch, Lange, Strassle and Tan [1, Theorem 1] gave a randomized polynomial-time algorithm with an NP oracle that finds a certificate of size $O(K^5)$, where $K$ is the circuit's worst-case certificate complexity. We fix the function family in advance, give the algorithm only the input bits, and consider the three budgets $K,K+1,K+2$ without an oracle.

For a total function $f: {0,1}^N -> {0,1}$, a certificate at $x$ is a set $S$ of input coordinates for which $y|_S = x|_S$ implies $f(y)=f(x)$ for every $y$. Its cost is $|S|$. Let $C(f)$ be the maximum over $x$ of the minimum cost. The selector outputs positions, and their sufficiency must hold for *every* completion.

For a family $f_N$ put $K=K(N)=C(f_N)$. Write $E_j$ if one uniform randomized polynomial-time selector outputs a certificate at cost at most $K+j$ with probability at least $N^(-c)$ for some constant $c$ and all sufficiently large $N$. Probability includes the uniform input and independent selector coins. Write $I_j$ for the same assertion on infinitely many lengths. Success always means exact sufficiency. A reduction need not be able to recognize success.

*Theorem 1.* For each $epsilon>0$ there is a uniform deterministic polynomial-time family $f_N$ with $K<=N^(1/2+epsilon)$, for which:

+ $E_0$ holds if and only if $dist subset.eq heu$, using polynomial-time samplable distributions and error-prone heuristic schemes.
+ $E_1$ holds if and only if infinitely-often one-way functions do not exist. $I_1$ holds if and only if ordinary one-way functions do not exist.
+ At cost $K+2$ there is a deterministic polynomial-time selector correct on all inputs.

At either $K$ or $K+1$, a deterministic selector correct on every input exists exactly when $upright("P")=np$. All coordinates can be made relevant. The construction encodes search and inversion questions in rows. One extra fixed coordinate lets the selector bypass one row. At $K$ some row must answer both kinds of questions; at $K+1$ only inversion remains compulsory. Section 6 treats the variant in which a public challenger must exhibit a violating completion. Section 7 compares the two orders of the sampler and solver quantifiers.

A heuristic scheme with error parameter $delta$ runs in time polynomial in the length and $1/delta$. For search we require that the joint probability of a YES input and failure to output a verified witness be at most $delta$. Outputs are checked, so there are no false witnesses. Repetition and Markov's inequality translate between joint error and the convention of bounded error outside a small exceptional set, with polynomial changes in precision. For decision-to-search see Section 5.

Use uniform polynomial-time function families on uniform seeds of polynomial length, with the security parameter given in unary and fixed polynomially bounded, computable input and output lengths. An inverse is *any* preimage. Ordinary one-wayness means every uniform PPT inverter has negligible success. Infinitely-often one-wayness means for every inverter and every constant $c>0$ its success is below $s^(-c)$ for infinitely many $s$. This latter formulation is equivalent to a shared infinite sequence with negligible success for each inverter: at stage $j$ combine the first $j$ verified inverters into one finite portfolio and choose a larger length where its success is below $s^(-j)$. Negations give, for each candidate family, an inverter with inverse-polynomial success infinitely often or eventually, respectively. Keeping the two quantifiers separate matters. The event $I_1 and not E_0$ expresses average-case hardness without ordinary one-way functions; $E_1 and not E_0$ uses the stronger absence of infinitely-often one-way functions. Compare the different approximation-factor characterization of Hirahara and Nanashima [2].

= The finite evaluator

We first specify an arbitrary payload of $p$ bits. Depending on it there are $m+1$ row tests $V_j(w,z)$ on two $n$-bit words. Rows $1,...,m$ have the same mixed test. Row zero has the special test. Assume $m,n>=1$ and that, for each payload and row, there exists an answer $w$ passing every challenge $z$. Only evaluation of $V_j$ needs to be efficient. Write
$ L=(m+1)n, quad a=4L, quad g=5L+m, quad K=p+g. $
In addition to the payload the input has a gate of $g$ bits, a bank of $a$ groups of $m$ bits each and $m+1$ rows. For every word position in a row there are two literals labelled zero and one, each the OR of a separate group of $m$ physical bits. There is also one unrestricted challenge bit per position. All coordinate sets are disjoint. The total length is
$ N=p+g+a m+(2m+1)L. $
A pair is empty if neither literal is present, double if both are present. A row is good if no pair is empty and, whenever the row has exactly one present literal per pair, its displayed word passes the test on its own challenge. Otherwise a nonempty row with a double pair passes without a test. Say the rows are full if *every* pair is double. The pass bit is true precisely when:

+ the gate contains a one;
+ if the rows are full, every bank group contains a one;
+ every row is good.

The output is the equivalence of even payload parity and the pass bit. This is a fixed polynomial-time evaluator for any polynomial-time tests. A point is *regular* if the gate and every bank group contain a one and the rows are full. Regularity is independent of the payload. Under uniform inputs the exceptional probability is at most $2^(-g)+(a+2L)2^(-m)$.

== Global upper and lower bounds

Always fix the payload. For a zero gate fix its $g$ zeros. A bad row can be fixed completely for $n(2m+1)<=g$ pins. On full rows with a failed bank group, preserve fullness by fixing one positive bit per literal and fix the failed group's zeros, costing $2L+m<=g$. These are all pass-bit rejections.

If the input passes but is not full, preserve a positive gate bit. Keep one missing literal absent by pinning its $m$ zeros, so the bank cannot become mandatory. Pin one positive bit for every present literal and all challenges, at total additional cost at most $1+m+3L<=g$. A double pair remains double, and a row that stays singleton displays its original word. These cases require no answers to any search problem.

On a regular input pin a positive gate bit and one positive bit per bank group. In each row choose an answer passing every challenge. Pin a positive bit from its designated literal at every position. Any completion keeping the row singleton displays this word. The non-payload cost is $1+a+L<=g$. The answers exist by hypothesis, not necessarily by an efficient procedure.

Conversely choose a zero gate, full rows and a funded bank. Flipping any gate bit changes the pass bit, and flipping any payload bit changes parity without changing the failed gate. Every certificate fixes these $p+g$ bits. Thus $C(f_N)=K$ exactly.

== The cost of avoiding an answer

On a regular input every certificate must fix the payload (sensitivity), one positive gate bit, a positive bit per bank group and at least one positive bit per pair. Otherwise zero the unprotected group or pair, preserving every fixed bit. The mandatory cost is $p+1+a+L$. A row containing exactly $n$ pins therefore contains only the designated positive bits; no challenge bit is fixed. Complete the row to the singleton word it prescribes and set its challenge arbitrarily, leaving other rows unchanged. Since the pass bit must remain true, this word passes *every* challenge. Reading it requires no search. Any row can instead be bypassed by paying one extra positive bit to keep a pair double.

#table(columns: (auto, auto, 1fr), inset: 5pt, stroke: 0.45pt,
  [*Budget*], [*Extra pins*], [*Consequence on regular inputs*],
  [$K$], [$m-1$], [Some mixed row reveals an answer.],
  [$K+1$], [$m$], [Some row reveals an answer; all mixed rows can be bypassed.],
  [$K+2$], [$m+1$], [Every row can be bypassed.])

For the first row of the table, information in a mixed answer will suffice to write *all* rows. In the second, both row types will reveal inversion answers. Malformed selector outputs can be discarded; even for incorrect masks candidate answers are always verified. Together with the exceptional construction this proves the third assertion of Theorem 1.

= A uniform source of questions

Take integer $s>=2$, $q=s^6$ and $n=4s q$. A query header chooses a program index in $1,...,s$ and an external length in $1,...,s$. Use ordinary binary fields of ceiling logarithmic width reduced modulo the range. Each choice has probability at least $1/(2s)$. With input $u$ of $s$ bits, simulate the selected program at the specified unary length using $u$ as its random tape for at most $s$ machine steps. Require a uniquely decodable length-tagged output padded to $s$ bits; use a prescribed default on overflow or failure. This defines $h(u)$ uniformly, including on malformed programs. A fixed polynomial-time sampler or map at external length $l$ is represented for every sufficiently large $s>=l^d$ for a suitable constant $d$; unused seed bits are ignored. Use a fixed enumeration including a constant-output program and a bounded witness verifier. For a universal simulation, the limit is on simulated steps and the simulation overhead is polynomial in $s$.

Put $d=ceil(log_2(64(s+2)))$, $M=s+d$. Choose a further index $i$ from $0,...,M$ in the same way and two independent uniform binary matrices $A,B$ of height $M$ and width $s$. A subscript denotes the indicated number of initial rows. Split a uniform $M$-bit target into $a_0,b_0$ of lengths $i,M-i$. Matrices and targets take exactly $M(2s+1)$ bits. Keeping unused rows in the header lets us move between levels in Section 6. An inversion query asks for $u$ such that
$ A_i u = a_0, quad B_(M-i) h(u) = b_0 $
over the two-element field. Pad the witness to $2s$ bits by requiring a zero suffix. A search query additionally requires the second half to be a padded satisfying assignment of the formula encoded by $h(u)$; malformed formulas have no witness. Use a standard formula encoding with at most its bit length many variables, padding unused assignment bits by zeros.

The payload includes $q$ independent search queries and $q$ independent inversion queries. A mixed row contains one $2s$-bit answer slot per query. The special row uses the inversion batch twice, with separate answer and challenge slots. A row rejects exactly if some slot's challenge is a valid witness but its proposed answer is not. Thus a word passes every challenge precisely when it answers every YES slot; every NO slot can be filled arbitrarily. Totality follows by a finite choice of witnesses. A mixed answer supplies the special row by copying its inversion answers.

All physical bits are relevant. The payload and gate were handled by the lower bound. A bank bit can be the sole positive bit in its group on full rows. A literal bit can be the sole positive bit of an otherwise empty pair while another pair keeps that row double. To expose a challenge bit, make the row singleton with an invalid proposed slot and set all other slots to valid answers whenever possible. For the slot in question take $i=s$, $A_s$ the identity, a constant output encoding a uniquely satisfiable formula, and matching targets. There is exactly one valid padded witness; toggling any of its bits destroys validity. The construction also works in a duplicated inversion slot because the two answer slots can be set separately.

== Lengths without unused coordinates

Let $p_0(s)$ be the field length above, of order $s^8$. Choose an integer $b>=2$ with $7/(2(2b+7))<epsilon$. For length $N$ choose the largest $s$ fitting the displayed length with $m=s^b$ and $p=p_0(s)$. Then increase $m$ to the largest fitting integer with $s$ fixed, and put every remaining bit in the parity payload. Consecutive base lengths have ratio tending to one; $m=Theta(s^b)$. Increasing $m$ by one costs $O(n m)$ bits, so the residual parity field adds only $O(n m)$ to the budget. In particular
$ N=Theta(s^(7+2b)), quad K=Theta(s^(7+b)), quad (7+b)/(7+2b)=1/2+7/(2(2b+7)). $
Every sufficiently large $s$ occurs at its strictly increasing base length; the full interval belonging to $s$ can be enumerated in polynomial time in $s$. Below a fixed cutoff use the OR of all bits if its budget meets the bound, or a constant function otherwise. Relevance and the asymptotic statements concern sufficiently large lengths.

= Transferring success

== From a batch to one question

Consider one batch of $q$ uniform independent questions. Include all other independent fields and random coins as auxiliary randomness. Suppose an algorithm gives verified answers to all YES questions simultaneously with probability $rho>=s^(-c)$. In the application one first restricts to regular inputs, subtracting a negligible probability and increasing $c$ if necessary. Embed a given question in a random position and fill the rest independently. Let $D$ be the set of YES questions on which this one-position procedure succeeds with probability below $tau=s^(-c)/(4q)$, of mass $mu$. Then
$ rho <= (1-mu)^q + q tau. $
Indeed, either the batch avoids $D$ or there is a solved occurrence in $D$. The expected number of solved occurrences there is at most $q mu tau$. This uses independence of questions but not of answers. Hence $mu=O((log s)/q)$, and polynomially many fresh trials and verification give a single-query algorithm with error $O((log s)/q)$. The argument also works with a generated distribution by taking the finite alphabet to be the generating seeds: the embedding algorithm uses only the public question, never the hidden seed of the embedded position.

== From an external sample to uniform queries

This step is a version of the Impagliazzo–Levin reduction [3,4]. Fix an external output $y=h(U_s)$ of mass $p_y>0$, put $k=ceil(-log_2 p_y)$ and use level $i=s-k$. Sample $A,a_0,B$ uniformly and set $b_0=B_(k+d) y$. With probability at least $3/8$ there is a surviving preimage of $y$ and no surviving seed of any other output.

For the first assertion retain an arbitrary subset of $2^(s-k)$ seeds of the fiber. The indicators $[A_i u=a_0]$ for distinct seeds are pairwise independent because $a_0$ is uniform and the difference of distinct seeds is nonzero. Their sum $Z$ has mean one and second moment at most two. The pointwise inequality $3Z<=2[Z>0]+Z^2$ on nonnegative integers gives probability at least $1/2$ of survival. For the second assertion each outside seed has probability $2^(-(s-k))2^(-(k+d))$ of surviving both tests. A union bound costs at most $2^(-d)<=1/8$. This isolates the *output*, not necessarily the seed.

For each fixed $k$, consider the subdistribution retaining just isolated samples whose mass selects that $k$. Relative to uniform matrices and targets at this level its density is at most $2^(d+1)=O(s)$: for given matrices and targets at most one isolated output contributes, and $2^(k+d)p_y<=2^(d+1)$. This is a subdistribution, not a law conditioned on successful isolation. No extra inverse probability of the level is hidden in the estimate.

Try every $k$ and verify extracted answers against the supplied $y$. An isolated inversion answer gives a preimage; an isolated search answer gives a satisfying assignment when $y$ is satisfiable. To quantify the loss, call a uniform YES query bad when the single-query algorithm's conditional success is below $1/2$. Its mass is at most twice the joint error. Fixing program and length costs $O(s^2)$ in density, and summing the conditional errors over levels costs another $O(s)$ because each level has probability at least $1/(2(M+1))$. The expected mass of isolated bad trials at the correct level is thus $O((log s)/s^2)$. Except for an $O((log s)/s^2)$ fraction of external inputs, this mass conditional on the input is below $1/8$, by Markov. On the remaining YES inputs one full pass succeeds with probability at least $(3/8-1/8)/2=1/8$. Repeating and verifying gives external joint error $O((log s)/s^2)$. This step never requires the original sampler coins of an externally provided formula.

= Complexity consequences

== The exact budget

If $E_0$ holds, Section 2 extracts a mixed answer on every successful regular input. Apply Section 4 to its search batch. For a given samplable SAT distribution at length $l$ and tolerance $delta$, take $s$ a sufficiently large polynomial in $l$ and $1/delta$, using the base length for $s$. This supplies a heuristic SAT search scheme with the requested precision. A polynomial-time NP verifier can be turned into a SAT formula with the witness recoverable, padded to a common polynomial length for each source length; the distribution remains samplable. Thus heuristic decision schemes follow for all such NP distributions.

Conversely assume $dist subset.eq heu$. Apply heuristic NP search to the single samplable mixture of the two query types, with error below $1/(20q)$. This use of search follows from decision as in [4, Section 4.2]: for a verifier with $t$ witness bits, randomly hash the witness into a bucket, trying every hash length up to $t+2$. For a set of $M>0$ valid witnesses choose a bucket count between $2M$ and $4M$. With a random affine binary hash, the probability of exactly one witness in bucket zero is at least $M/H-M(M-1)/H^2>=1/8$, where $H$ is the bucket count. Ask nonadaptive NP questions for each witness bit being one in that bucket. If isolation succeeds and those answers are correct, the reconstructed word verifies. Repeat to the desired accuracy. A uniform mixture over the bit and length indices is samplable, so taking heuristic error smaller by the polynomial number of questions bounds all errors by a union bound. For this application all counts and precisions are fixed polynomials in $s$; encode the parameter and pad to a strictly increasing length, sampling harmless defaults elsewhere. By another union bound both batches are solved with constant probability. Fill NO or failed slots arbitrarily, and use the regular construction. This proves $E_0$.

== The inversion budget

If $E_1$ or $I_1$ holds, the row guaranteed by extraction answers the inversion batch. At the corresponding lengths, Section 4 inverts every represented polynomial-time function on its natural output distribution with high probability. To handle sparse good lengths, for each external length $l$ try every $s$ in $[l^d,(l+1)^d)$ and every physical length belonging to it; $d$ is chosen sufficiently large for the function's clock and encoding. Try all levels, and keep a verified inverse. There is polynomial work in $l$, and infinitely many good physical lengths yield infinitely many distinct external lengths. Eventual success yields eventual inversion. This rules out ordinary one-way functions from $I_1$ and infinitely-often ones from $E_1$.

For the converse let $H$ consist of the raw header bits and matrices, and form the polynomial-time map
$ (H,u) mapsto (H,A_i u,B_(M-i) h(u)). $
For a fixed header every solvable target has conditional probability at least $2^(-s)$ under this generated distribution, whereas its uniform target probability is $2^(-M)$. Thus an error bound under generation controls the mass of uniform YES errors; no regularity of the fibers is required. Take the product of $s^9$ independent copies. The absence of the corresponding one-way functions supplies a single inverter with inverse-polynomial product success at the required lengths. A successful inverse solves every coordinate because each header is part of the output. Section 4.1 with $s^9$ positions gives a single-query error of order $(log s)/s^9$, sufficient for the $s^6$ uniform inversion questions. Copy the answers into the special row and bypass all mixed rows. The base lengths suffice for infinitely-often success, and the same inverter works at every physical length of a good parameter for eventual success. The map has $d$ more output than input bits per coordinate; if equal lengths are desired, append $d$ ignored *input* bits per coordinate. This leaves the image distribution unchanged. This completes the average-case proof.

== Worst-case selection

To encode an arbitrary SAT instance, include an inversion query whose seed contains a formula prefix followed by an assignment. The fixed program outputs a bit indicating whether the parsed assignment satisfies that formula. Choose the first matrix to project onto the prescribed prefix (including its length), and the second matrix to test the output indicator against one, with all remaining rows zero. Padding allows enough assignment bits and simulation time. This inversion query is solvable precisely for satisfiable formulas. Use a regular input. Either budget through $K+1$ reveals a candidate assignment which can be checked; no solver can fabricate an assignment on a NO instance. Conversely $upright("P")=np$ permits deterministic search for every YES slot by standard prefix restriction. Thus both budgets have the stated worst-case characterization.

= Public challenges on uniform inputs

A selector is *secure against public challenges* at a budget if it always returns a well-formed mask within budget and for every PPT challenger the following event has negligible probability: on seeing the uniform input and the actual mask, the challenger outputs an agreeing completion with a different function value. This is a computational test of sufficiency, not a requirement that the mask be a certificate. Coins are initially independent. All algorithms below get the relevant size parameter in unary.

For a samplable distribution of instances of a polynomially balanced, polynomial-time witness relation, call a PPT finder $F$ *dominant* if for each PPT competitor $B$,
$ bb(E)_y [b(y)(1-f(y))] " is negligible", $
where $b,f$ are their conditional verified success probabilities. Equivalently no competitor improves the mean success by more than a negligible quantity: for the reverse implication compete with the portfolio running both and verifying. This is not optimality in running time as in [5]. In the *seeded* version the competitor also receives the sampler's actual tape while the finder does not.

*Theorem 2.* For the family of Theorem 1, public security by a PPT selector on uniform inputs is equivalent to the following properties at the stated costs:

+ At $K$: for each polynomial-time samplable NP search problem there exists a dominant finder. Requiring dominance even against seeded competitors gives the same condition.
+ At $K+1$: for every polynomial-time function family there exists one PPT inverter whose failure on generated images is negligible.
+ At $K+2$: unconditional, even against unbounded challengers.

A finder or inverter can depend on the problem but not the competitor or requested precision. In particular the second condition in this theorem should not be confused with the absence of infinitely-often one-way functions in Theorem 1.

== Reading and writing challenged masks

On regular inputs the mandatory conditions of Section 2 can be tested without an oracle. Missing payload, gate, bank or pair protection gives an explicit violating completion by a single flip or by zeroing an unprotected group or pair. Otherwise choose the first row with exactly $n$ pins of the required type, mixed at cost $K$, arbitrary at cost $K+1$. Its existence uses just the count. A witness to any unanswered slot gives a violating completion: make the row singleton at the pinned word and put that witness in the corresponding challenge slot. This does not require testing whether the other slots have answers.

Embed a uniform question in the first slot of its batch, at the base length for $s$, filling everything else uniformly. Read that slot of the selected row, using its first occurrence if duplicated. Fail on exceptions, failed mandatory checks or invalid answers. Any public competitor beating this finder gives a challenger using the preceding completions, losing at most the negligible irregular probability. Thus security yields dominant finders for both question types at $K$, and for inversion at $K+1$.

Conversely, use dominant finders for the required uniform questions, independently in each slot, and substitute a fixed default on failure. At $K$ pin the mixed answer in each mixed row and copy its inversion part into the special row; at $K+1$ bypass the mixed rows. Handle exceptional inputs exactly. Any successful challenge reveals a valid witness for some slot whose designated finder failed. The challenger sees the randomized output; independence of these two events cannot be assumed.

For one position, conditional on its public question $y$, let $u(y)$ be the probability of a successful attack charged to that position. Then $u<=1-f$. A public competitor on $y$ can simulate the entire experiment including that run of the finder and the challenger and return the exposed witness, so its success $b$ is at least $u$. Consequently
$ (bb(E) u)^2 <= bb(E) u^2 <= bb(E) [b(1-f)]. $
To cover all physical lengths belonging to $s$ and all positions, the competitor chooses the length and position with at least inverse-polynomial probability each. Apply the same inequality to the resulting mixture, charging just one failing slot per attack. The total loss is polynomial and the square root of a negligible function is negligible. This argument would even permit disclosure of the selector's random tape.

== Transporting a competitor through the hashes

Ordinary distributional reductions do not automatically preserve what an independent competitor knows [3, footnote 1]. Here the levels of Section 3 allow an explicit transport. Fix a sampler $y=h(r)$, padding its tape to $s$ bits and its output as in Section 3. For general NP search use a witness-preserving circuit or formula encoding of the instance with a readable copy of the instance; for inversion use the function itself. Take $s$ to be a sufficiently large fixed polynomial of the external parameter. Fixing program and length in the uniform header costs only a polynomial factor; the external parameter is readable there. Write $F$ for the corresponding dominant uniform-question finder.

For a given seed $r$ let $L_y$ be its output fiber size and $ℓ=ceil(log_2 L_y)+d<=M$. Draw the full matrices once. Plant the targets $A_i r, B_(M-i)y$ at each level $i$. Let $E$ be the event that the seed is unique at every level from $ℓ$ through $M$, considering just the hash constraints. Conditional on each seed, the failure probability is at most
$ sum_(i=ℓ)^M (L_y 2^(-i)+2^(-d)) <= (M+3)2^(-d) <= 1/4 . $
The first term counts same-output collisions; a different output needs both independent collisions. For fixed matrices and level, each retained target comes from at most one seed. Thus this planted subdistribution, restricted to $E$ and $ℓ<=i$, has density at most $2^d$ relative to uniform targets. Neither restriction is tested algorithmically.

Let $f_i$ be the conditional success on the planted query. At $i<M$ a public competitor drops the last output-hash bit, tries both extensions of the seed target, runs $F$ on both children and checks their answers on the parent. On $E$ in the retained range it succeeds with probability at least $f_(i+1)$, because the true child's only possible seed is $r$. At level $M$ solve $A_M r=a_0$ by elimination. In the search case use the recovered tape to run an arbitrary seeded external competitor of success $beta(r)$, producing the assignment by witness encoding. In the inversion case the seed itself solves the query, so put $beta=1$. Write $f_(M+1)=beta$. These rules form one uniform competitor, with no knowledge of $ℓ$. By domination, the density bound and the polynomial cost of selecting a level,
$ bb(E) [bold(1)_E beta (1-f_ℓ)] <= bb(E) [bold(1)_E sum_(i=ℓ)^M f_(i+1)(1-f_i)] " is negligible". $
The pointwise inequality follows by chaining $c(1-a)<=b(1-a)+c(1-b)$ for probabilities. This also works when different witnesses exist for the same output.

Now given just $y$, try all levels with fresh uniform matrices and uniform $a_0$, setting $b_0=B_(M-i)y$. Verify against $y$ before accepting. Let $v(y)$ be the success of one pass, $t(y)=bb(E)[bold(1)_E f_ℓ ∣ y]$ and $C=2^(d+1)$. Then $t<=C v$: for fixed matrices the good seeds in this fiber have distinct first targets at $ℓ$, and $L_y/2^ℓ >=1/C$. No successful trial needs to detect uniqueness.

For clarity, let $e_beta(y)=bb(E)[bold(1)_E beta (1-f_ℓ) ∣ y]$. Its mean is negligible. In the search case the same holds for $e_v$ by using the one-pass public procedure as the external competitor; in inversion $e_v<=e_1$. We have
$ (3/4) bb(E)[beta ∣ y] <= e_beta(y)+t(y), quad v(y)(3/4-t(y)) <= e_v(y). $
If $t<=1/2$, the right side of the first bound is at most $e_beta+4C e_v$. Otherwise $v>=1/(2C)$ and $2 C s$ independent passes fail with probability at most $exp(-s)$. Multiplying by the repeated finder's failure and averaging proves seeded dominance for search and negligible failure for inversion. The finder is independent of the chosen competitor.

For the reverse directions, the first condition applies directly to both uniform question types. For the second, invert the single header-preserving map of Section 5.2 with negligible error. Its generated distribution dominates uniform YES errors, so polynomially many slots still give negligible error. This proves Theorem 2.

= The order of the quantifiers

If the *same* selector must withstand public challenges under *every* PPT sampler of inputs, at either $K$ or $K+1$ existence is equivalent to $"NP"="RP"$, or to $"P"="NP"$ for deterministic selectors. Indeed embed a circuit by the prefix construction of Section 5.3 using a readable encoding of the circuit and the bounded circuit verifier. Choose a strictly increasing polynomial parameter and deterministic regular fields; write the same query into every inversion slot. An independent witness finder for the original circuit can fill a challenge with its encoded seed. The mask reader therefore gives one CircuitSAT finder against which no public counterexample can have noticeable joint probability. The public dichotomy [6] gives the conclusion. Conversely amplify RP search to exponentially small failure per slot, or use exact deterministic search.

For any fixed polynomial clock, taking the verified portfolio of the first $floor(log_2 n)$ programs truncated to that clock times $ceil(log_2 n)$ in [6] gives a common infinite sequence of lengths against every fixed finder within the clock, assuming $"NP"!="RP"$. The event that the portfolio fails entails simultaneous failure for independent tapes.

== A relativized obstruction to one sampler

The following adaptation of the stratified oracle method [7] illustrates the problem with exchanging quantifiers. There is a recursive oracle relative to which even a language in $"UP" ∩ "coUP"$ is outside BPP, but *each* PPT sampler of oracle circuits admits a deterministic polynomial-time oracle finder with negligible probability of missing a satisfiable output. Hence no argument valid for all oracles can deduce a single distribution defeating every finder from this worst-case hypothesis.

Use active lengths $m_1=16^6$, $m_(j+1)=2^(m_j)$. A raw equality query at key $z$ of length $m$ tests a proposed $m$-bit string against a hidden value $Y_z$, zero at inactive lengths and independently uniform at the current active block. Let $L_m=log_16 m$. At each active length take nested sets $D_0 ⊇ ... ⊇ D_(L_m)$ of keys, starting with all keys and choosing each next set uniformly in the preceding one with size $2^(m-i sqrt(m))$ at level $i$, independently of all raw values. Use empty sets above this range and at inactive lengths.

A helper query names a circuit of size and encoding length at most $T$, a witness or success-flag bit, and padding of length $T^2$, with $T>=16$. It returns the indicated bit of the lexicographically first satisfying input whose evaluation makes no direct raw query at a key in the mask of level $i(T)=floor(log_2 log_2 T)$ at its key length, or flags failure if none exists. Nested helper calls use actual answers. Use explicit oracle-gate wires, so lengths and counts of queries in an evaluation are bounded by the circuit encoding length. Malformed requests return zero. Nested parameters are at most $sqrt(T)$, decreasing the level by at least one. Induction shows the helper depends only on masks up to its level and on raw values outside the masks at that level.

A sampler on $1^n$ with polynomial clock $T>=max(n,16)$ can be served by querying the helper at parameter $T$ for all bits of its output circuit's witness. Take $m<=T<2^m$ at the latest active block. Earlier masks are empty at this level and future keys are unreachable. Unless $i(T)<=L_m$ the answer is exact. Otherwise $T<U_m=2^(2m^(1/4))$. Condition on raw values, earlier blocks and masks through level $i(T)-1$. The sampler transcript for each fixed tape is determined: every helper it queries has lower level. So is the first genuine satisfying witness, if any, since all helper gates in its circuit have lower level too. Each of at most $T$ direct raw queries by this witness hits the new mask with conditional probability at most $2^(-sqrt(m))$. Thus mean failure over block choices and sampler tapes is at most $T 2^(-sqrt(m))$.

At block $j$ target one decision machine from an effective enumeration repeating each infinitely often, limited to $U_m$ steps. Take $z=min D_(L_m)$ in lexicographic order. The first bit of $Y_z$ defines a language in both unambiguous classes by guessing the unique value (handle empty input separately). Every accessible helper has level at most $L_m$, hence is independent of this value given the masks and other rows. A fixed tape's transcript with all guesses at this key answered negatively differs from the true one with probability at most $U_m 2^(-m)$. The mean decision success is at most $1/2+U_m 2^(-m)$, so by Markov the probability of success at least $2/3$ is at most $3/4+(3/2)U_m 2^(-m)$.

Simultaneously require failure at most $2^(-sqrt(m)/2)$ for the first $j$ samplers at every $n<=T$ and integer $m<=T<U_m$, truncated at $T$. Markov and a union bound cost at most $j U_m^3 2^(-sqrt(m)/2)<1/8$. A block meeting all requirements exists and can be selected by finite exhaustive search over masks, values and random tapes. No future block is consulted. This gives a recursive oracle. Every polynomial decision clock is eventually untruncated on its stages. For each fixed sampler at all sufficiently late stages the failure bound when nonexact is at most $2^(-(log_2 n)^2/8)$, as required.

= Formalization

`AdjacentBudgets.lean` proves the exact worst-case certificate complexity under the numerical and totality hypotheses of Section 2. It constructs the masks for the upper bounds and recovers an answer passing every challenge from a row with exactly $n$ pins. `Batching.lean` proves the finite batch inequality, the $3/8$ isolation bound from the two moments and the outside-event count, and the density estimate for maps with bounded contributing fibers. `Comparison.lean` proves the finite inequalities for adaptive disclosure, the comparison chain and the two conditional error regimes in Section 6.

= References

#let refitem(i, authors, title, url) = block(above: 0.5em, below: 0.5em)[\[#i\] #authors #link(url)[#emph(title)] ]
#refitem(1, "G. Blanc, C. Koch, J. Lange, C. Strassle and L.-Y. Tan.", "Certification with an NP Oracle. ITCS 2023.", "https://arxiv.org/abs/2211.02257")
#refitem(2, "S. Hirahara and M. Nanashima.", "A Sharp Characterization of Pessiland. ECCC TR26-052.", "https://eccc.weizmann.ac.il/report/2026/052/download/")
#refitem(3, "R. Impagliazzo and L. A. Levin.", "No Better Ways to Generate Hard NP Instances than Picking Uniformly at Random. FOCS 1990.", "https://www.cs.bu.edu/fac/lnd/pdf/samp.pdf")
#refitem(4, "A. Bogdanov and L. Trevisan.", "Average-Case Complexity. Foundations and Trends in Theoretical Computer Science, 2006. Sections 4–5.", "https://arxiv.org/abs/cs/0606037")
#refitem(5, "E. A. Hirsch and D. Itsykson.", "On optimal heuristic randomized semidecision procedures, with application to proof complexity.", "https://arxiv.org/abs/0908.2707")
\[6\] _Independent witness recovery on hard CircuitSAT instances._ Theorem 1.
#refitem(7, "R. Impagliazzo.", "Relativized Separations of Worst-Case and Average-Case Complexities for NP. CCC 2011.", "https://www.ias.edu/sites/default/files/math/csdm/10-11/rimpagliazzo_relativized_separation_of_worst_case_complexity.pdf")
