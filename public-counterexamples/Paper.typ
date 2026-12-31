#set document(title: "Independent witness recovery on hard CircuitSAT instances", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.03in, y: 0.93in), numbering: "1")
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.64em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.1em, below: 0.55em, text(size: 14pt, it))
#let pr = math.op("Pr")
#let av = math.op("E")
#let endproof = h(1fr) + $square$
#let sat = [CircuitSAT]
#let cite(url, name) = link(url, text(fill: rgb("#234761"), name))
#align(center)[#text(size: 18pt, weight: "bold")[Independent witness recovery \ on hard CircuitSAT instances]

#v(0.35em)
Daniel Berlin#footnote[The sampling and calibration estimates are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/public-counterexamples")[github.com/dberlin/random-agent-research/tree/main/public-counterexamples].] \
#text(size: 10pt)[16 December 2026]]
#v(0.4em)
#block(inset: (x: 1.4em))[
*Abstract.* Suppose $"NP" != "RP"$. For every randomized polynomial-time #sat search algorithm $F$ and integer $c>=1$, we construct a polynomial-time sampler and an independent polynomial-time witness finder. For infinitely many $n$, the finder solves the sampled $n$-bit circuit and $F$ fails on it with joint probability at least $1-n^(-c)$. The finder sees only the circuit. Under the assumption $"NP" subset.not.eq "BPP"$, Bogdanov, Talwar and Wan generated formula–witness pairs that, with probability $1-o(1)$, certify a formula on which a prescribed randomized SAT search algorithm fails with probability greater than $2/3$. Here the sampler and finder share neither a witness nor random coins. Both algorithms may depend on $F$ and $c$.]

= Introduction

A sampler that produces a hard satisfiable formula together with a witness can discard the witness. Can a second algorithm recover a witness from the formula alone? Drawing another pair will generally give a different formula. We construct a sampler for which an independent algorithm succeeds on the *same* circuit. The proof tests a solver on fresh random tapes and uses its replies on related circuits to make two independent searches reach the same witness.

Use a binary encoding of Boolean circuits with a self-delimiting description and polynomial-time readable padding. A length-$n$ circuit has at most $n$ input bits. The verification relation $V(x,w)$ takes two $n$-bit strings and checks syntax, a satisfying input, and canonical zero extension of the input to $n$ bits. Invalid descriptions have no witnesses. Fix an efficiently computable invalid dummy at each length. One can reserve a leading bit for this purpose. Include in the encoding a syntactic way to store literal constants, including unused constants, so that a circuit constructed below can carry a readable header. This is ordinary padded #sat; no secret information is built into the verifier.

A *finder* runs in probabilistic polynomial time (PPT) and verifies every answer. We count any other output as failure. All machines are uniform, with worst-case polynomial clocks. Write $s(x) = pr[F(x) " succeeds"]$. In a *public counterexample* experiment $G(1^n)$ produces an $n$-bit string $x$. Then $B(x)$ and $F(x)$ run with fresh mutually independent coins, independent of the sampler. The only information passed from $G$ is $x$ itself. Write
$ J_n(G,B;F) = pr[B(x) " succeeds and " F(x) " fails"]. $

*Theorem 1 (public dichotomy).* Fix $F$ and an integer $c >= 1$. Set $k(n)=20 n^(c+1)$. There are PPT machines $G,B$, depending on $F,c$, such that at least one of the following holds:

+ For all sufficiently large $n$, every satisfiable $x$ of length $n$ has $s(x) > 1/(100 k(n))$.
+ For infinitely many $n$, $J_n(G,B;F) >= 1-n^(-c)$.

The alternatives can overlap. The sampler and finder use the clock of $F$, and the same pair of machines works without knowing which lengths are bad.

*Consequences.* If $"NP" != "RP"$, the second assertion holds for every $F,c$. Indeed, in the first case run $F$ independently $100 k(n)$ times and verify. The false-negative probability is at most $exp(-1)$; finitely many short lengths can be handled by exhaustive search. There are no false positives. Conversely, if $"NP" = "RP"$, an RP decision algorithm and the usual search by fixing successive input bits give a finder with exponentially small worst-case failure on satisfiable inputs. Amplify each restricted decision to error at most $2^(-2n)$ and union bound over the at most $n$ adaptive steps, conditioning on the past. Thus
$ "NP" = "RP" quad arrow.l.r quad exists F forall G,B : J_n(G,B;F) " is negligible". $
Negligible means eventually smaller than $n^(-a)$ for each fixed $a>0$. With $F$ required deterministic, and $G,B$ still PPT, the corresponding equivalence is $"P" = "NP"$: the first alternative for deterministic $F$ forces exact success beyond a finite cutoff.

= From small public advantages to near certainty

We first isolate the amplification issue. At a public length $m$, let $D$ be any efficiently sampled proposal and $H$ an independently runnable verified competitor. Put $h(x)=pr[H(x) " succeeds"]$ and define the *exposure*
$ R_d(D,H) = av_(x <- D) [bold(1)_(s(x)<=d) h(x)], quad d = d(m) = 1/(4 m^c). $
An indicator only appears in the analysis; the machines never test this event exactly.

*Lemma 2 (filter).* For a positive, efficiently computable inverse polynomial $tau <= 1$, put $eta=d tau/4$ and $r=ceil(1/eta)$. There are public machines with joint success at least $1-4d$ whenever $R_d >= tau$.

_Proof._ A proposal trial draws $x$ and estimates $s(x)$ by the fraction of successes in $ceil(1/(eta d^2))$ independent runs. Accept if the estimate is at most $3d/2$ and one independent run of $H(x)$ succeeds. Discard the witness. Try at most $r$ times; output the first accepted $x$ or a dummy on exhaustion. The public finder tries $H(x)$ up to $r$ times on independent coins and returns any verified answer.

Let $a(x)$ be the per-trial acceptance probability conditional on $x$, $A=av a$, and $W=av[a (1-(1-h)^r)(1-s)]$. The variance of the empirical mean of $l$ independent Bernoulli trials is at most $1/(4l)$; Chebyshev gives error probability at most $eta$ past either margin $d/2$. Hence $0<=a<=h$, $h<=a+eta$ when $s<=d$, and $a<=eta$ when $s>2d$. Thus $R_d<=A+eta$ and $a s<=2d a+eta$ pointwise. For $0<=z<=1$,
$ (r+1) z (1-z)^r <= sum_(j=0)^r z(1-z)^j = 1-(1-z)^(r+1) <= 1 . $
In particular $a(1-h)^r<=eta$. Combining the two losses gives $(1-2d)A<=W+2eta$. When $R_d>=tau$, we have $4eta<=d R_d<=d(A+eta)$, so $2eta<=d A$ and $A>0$. Consequently $W>=(1-3d)A$, and $A(1-A)^r<=eta$ implies $(1-A)^r<=d$. Success over the independent trials is exactly
$ sum_(j=0)^(r-1) (1-A)^j W >= (1-3d) (1-(1-A)^r) >= 1-4d . $
The factorization defining $W$ uses new runs on the public input; replaying the sampler's successful run would not justify it. #endproof

In particular, absence of *any* near-certain public counterexample infinitely often implies that $R_d$ is negligible for each PPT proposal and competitor. We will need only one polynomial precision and a finite mixture. This avoids taking limits over a growing family of algorithms.

= A circuit and two ways to challenge it

Fix an inner length $n$ and let $q=q(n)=n^a$ for a fixed sufficiently large integer $a>=2$. Write $k=k(n)$, $d=d(n)$, $e=d(q)$. For a prefix $p$ of length at most $2n$, generate a circuit $Q_n(r,p)$ of length exactly $q$ with $k$ independently uniform random tapes $r$ for $F$ on length $n$. Its accepting inputs encode pairs $(x,w)$ of $n$-bit strings satisfying

+ $x w$ extends $p$ and $V(x,w)=1$;
+ $F(x)$ fails on every tape in $r$.

The header includes $n,p$ and is readable from the circuit. It can include $r$ as well. The actual primary inputs are the $2n$ bits of the pair; the witness supplied to the #sat verifier is zero-extended to length $q$. A fixed circuit simulating the clocked verifier and $k$ clocked runs can be constructed uniformly in polynomial time, for example by unrolling the time-indexed configurations of a fixed machine. A polynomial bound on the encoded size, including lengths and literal data, gives an effective $a$ after increasing it for constants. We need this only for sufficiently large $n$; use dummies below an effective encoding cutoff. Lengths in the image of $q$ and their preimages are efficiently recognizable. No part of $Q$ calls a solver at its own length.

Let $t(p)$ be the probability that $F$ solves a fresh $Q_n(r,p)$, averaging over both the table and $F$'s private coins. For a nonterminal prefix let $u_b(p)$ be the probability it does so with next bit $b$, so $t(p)=u_0(p)+u_1(p)$. Put
$ gamma = gamma(n) = 1/(2 n k(q)), quad gamma <= e/4 . $
Except on a table event of probability at most
$ Delta = 2^n (1-d)^k <= 2^n exp(-5n), $
no input $x$ with $s(x)>d$ passes the table, simultaneously for all $p,w$. Indeed a fixed such $x$ passes with probability at most $(1-d)^k$; there are only $2^n$ choices. Alternatively, put $L=4n^c$. As $L d=1$, summing the first $L$ geometric terms gives $1-(1-d)^L >= L d (1-d)^L$. Thus $(1-d)^L<=1/2$ and $Delta <= 2^n (1/2)^(5n)=16^(-n)$. In particular $k Delta <= gamma/8$ eventually. The simultaneous test is necessary because the answer may depend on the entire table.

== Local comparison

Consider a *source* prefix $p$ and a *target* prefix $v$. Allow either $v=p$ (keep every successful source answer) or $v=p b$ (keep only answers with next bit $b$). Let $z$ denote the probability of keeping, respectively $t(p)$ or $u_b(p)$. The following experiments are conditional descriptions at a fixed prefix, not an assumption that this prefix can be found efficiently.

- *Inner proposal, length $n$.* Run $F$ on a fresh source circuit; output the inner $x$ on success, dummy otherwise. Use $F$ as the independent competitor. Call its exposure $R$ at cap $d$.
- *Outer proposal, length $q$.* Output a fresh target circuit. The competitor reads its prefix and independently generates a source circuit with the same prefix or the parent prefix, according to the comparison. Run $F$ on that circuit and keep as specified. Verify the padded pair on the actual target. Call this exposure $S$ at cap $e$.

*Lemma 3 (transfer and gap).* If $k R <= gamma/8$, $k S <= gamma/8$, and $k Delta <= gamma/8$, then $z>=gamma$ implies $t(v)>e/2$.

_Proof._ Under the source experiment let $I$ indicate a kept reply. Then $av[I s(x)]<=R+Delta$: low scores are charged to $R$, since that experiment's competitor succeeds with probability $s(x)$, and high scores with a successful reply require the exceptional table. For a fixed target circuit $y$ let $h(y)$ denote the outer competitor's success probability. The competitor uses independent source randomness and does not use the target table until verification. Thus $h(y)<=z$ for every target, and averaging over fresh target tables gives
$ av h = av[I(1-s(x))^k] >= z-k(R+Delta). $
In the other direction, $av h <= S + z pr[s(y)>e] <= S+z t(v)/e$ by Markov's inequality. If $t(v)<=e/2$, then $z/2 <= S+k(R+Delta)<=3gamma/8$, contradicting $z>=gamma$. #endproof

The pointwise bound $h(y)<=z$ matters: a plain bound by one would lose a factor of $z$ in the conclusion. Likewise the product formula concerns the *mean* over both tables, not a guarantee for every target.

= A walk that can be run twice

Start at the empty prefix. At a current prefix $p$, estimate $t(p 0)$ from fresh independent trials, each generating a new circuit and running $F$ once. Append zero if the estimate exceeds $3e/8$, and one otherwise. Use
$ epsilon = 1/(4n), quad l = ceil(16/(epsilon e^2)) $
trials per step. If $t(p 0)>e/2$ the walk takes zero with probability at least $1-epsilon$; if $t(p 0)<gamma<=e/4$ it takes one with at least this probability. Both follow from the same variance bound at distance $e/8$. Stop after $D=2n$ steps. Write $P_i$ for the random prefix at depth $i$.

To sample intermediate prefixes, choose a depth $i$ among $0,...,D-1$ with each probability at least $1/W$, $W=4n$. For instance draw $ceil(log_2 D)$ bits, mapping out-of-range values to zero. Then run the walk up to depth $i$. Use four comparisons at the resulting $p$:
$ (p,p), quad (p,p 0), quad (p,p 1), quad (p 0,p 0). $
Each gives an inner and an outer proposal as in Lemma 3, now averaged over the random prefix. The fourth comparison ensures a gap for the zero child even when that child is not reached. There is one more proposal at length $n$: finish the walk to get $x w$ and output $x$. Its competitor independently repeats the full walk and submits its answer if the first half agrees and verification passes. Call this the *leaf proposal*.

*Lemma 4 (root bound).* Suppose every averaged inner and outer exposure $U$ at the designated cap satisfies $W k U <= gamma/16$, and the leaf exposure is less than $1/4$. Then for all sufficiently large $n$, $t(emptyset)<gamma$.

_Proof._ At any depth $i<D$, if $pr[P_i=p]>=1/2$, each conditional exposure at $p$ is at most $2 W U$ for the corresponding proposal. This follows by retaining just the contribution of that atom and depth; all contributions are nonnegative. Thus Lemma 3 applies to all four comparisons there. This step uses a single random-depth sampler, not a separate asymptotic bound for each depth.

Suppose $t(emptyset)>=gamma$. Inductively there is a prefix $p$ at each depth $i<=D$ with $t(p)>=gamma$ and $pr[P_i=p]>=1-i epsilon >=1/2$. The claim holds at depth zero. At a nonterminal such prefix the same-prefix comparison gives $t(p)>e/2$.

- If $t(p 0)>=gamma$, the fourth comparison gives $t(p 0)>e/2$, so the walk takes zero with probability at least $1-epsilon$.
- Otherwise the second comparison forces $u_0(p)<gamma$. Hence $u_1(p)>e/2-gamma>=gamma$. The third gives $t(p 1)>e/2$. The walk takes one with probability at least $1-epsilon$.

In both cases the new atom has probability at least $(1-i epsilon)(1-epsilon)>=1-(i+1)epsilon$. The predicate selecting the ideal branch is never evaluated by the walk.

At full depth our atom is a specific $x w$. Positive $t(x w)$ implies validity; if $s(x)>d$, then $t(x w)<=Delta<gamma$. Therefore $s(x)<=d$. Two independent walks both give this same pair with probability at least $1/4$. The leaf exposure is at least that large, a contradiction. #endproof

= Closing the recursion with one seed

We now specify the finite mixture and prove Theorem 1. At public length $m$ reserve distinct five-bit labels for the four inner proposals and the leaf proposal with $n=m$, the four outer proposals with $q(n)=m$, and a further proposal outputting $Q_n(r,emptyset)$ when $q(n)=m$. Use dummies for missing lengths and unused labels. The label is never supplied to the competitor. Let $H$ try all applicable competitor strategies on the input, using fresh randomness and returning any verified answer. It includes $F$ itself, the walk recovery, the same-prefix and parent strategies, and the chain strategy below. It can reject malformed requests and enforce all clocks. For instance a parent strategy reads the last bit of the target prefix, deletes it, and constructs the corresponding source. Verification prevents any ambiguity on other inputs from reducing success. For every component, $H$'s conditional success is at least that of its intended strategy. Thus each component exposure is at most 32 times the exposure of the mixture at the same length.

*Chain strategy.* Fix temporarily one valid pair $(x_0,w_0)$ at length $n_0$ above the encoding cutoff. Set $n_(i+1)=q(n_i)$. On a top root circuit of length $n_(i+1)$, privately generate fresh independent root circuits $x_j=Q_(n_(j-1))(r_(j-1),emptyset)$ for $1<=j<=i$. For each $j>=1$ let $w_j$ be the zero-extended encoding of $(x_(j-1),w_(j-1))$ of length $n_j$. Submit the encoding of $(x_i,w_i)$ on the actual top circuit. The top table came from the sampler; no intermediate table need come from it. The number of levels is at most logarithmic in the public length, and all strings and computations have polynomial size in that length.

*Remark (eliminating the seed from the code).* For existence, one suitable finite seed can be hardwired. To specify $H$ in advance, use every valid seed pair of total width at most $floor(log_2 m)$ whose length lies on an orbit reaching $m$ in at least one step, above the encoding cutoff. Test by iterating $q$ with saturation above $m$. There are at most $2m$ strings to inspect. Run the corresponding trials independently and verify. For every fixed seed this includes its trial at every sufficiently late level of its orbit. This version, used in the mixture, does not need to identify the good seed or estimate its score.

*Choice of precision.* At length $m$ use Lemma 2 on the mixture and $H$, with
$ tau(m)=gamma(m)/(512 W(m) k(m)), quad eta(m)=d(m) tau(m)/4 . $
All functions here are explicit. Writing $A=a(c+1)$, we have
$ 1/tau(m)=1638400 m^(A+c+3), quad 1/eta(m)=26214400 m^(A+2c+3). $
The retry count is $ceil(1/eta)$ and the screening sample count is $ceil(1/(eta d^2))$, of degrees $A+2c+3$ and $A+4c+3$, respectively. Each walk step uses $1024 n^(2a c+1)$ trials. The clock of $F$ and circuit construction further affect total running time. In particular no unlimited or expected-time rejection sampling occurs.

_Proof of Theorem 1._ Let $G,B$ be the filtered machines. If the second alternative fails then eventually the mixture has exposure less than $tau(m)$ at every length $m$. As $tau$ decreases, the four inner and four outer proposals at inner length $n$ all have exposure less than $32 tau(n)$, and similarly for the leaf. Hence $W k U <= gamma/16$ and the leaf exposure is less than $1/4$. Lemma 4 gives, for every sufficiently large $n$,
$ t_n := t(emptyset) < gamma(n), quad k(q(n)) t_n <= 1/(2n). $

Choose any $n_0>=8$ beyond all these cutoffs. Suppose some valid seed there has $k(n_0)s(x_0)<=1/100$. Let $D_i$ be the law of the top circuit at length $n_(i+1)$ and $h_i(y)$ the conditional success of the *single* seed trial on that circuit. Put $v_i=av_(D_i) h_i$. Then
$ v_0=(1-s(x_0))^(k(n_0))>=99/100, quad av_(D_i) s = t_(n_i), $
$ v_(i+1)=av_(y <- D_i) [h_i(y) (1-s(y))^(k(n_(i+1)))] >= v_i - k(n_(i+1)) t_(n_i) . $
The equality conditions on the previous top circuit, now privately generated. Given it, the witness from below and the next table are independent. It would not be justified to replace the expectation of this product by a product of expectations.

Since $n_(i+1)>=2n_i$, the loss is at most $1/(2n_i)<=1/n_i-1/n_(i+1)$. Induction gives $v_i>=3/4+1/n_i$ for all $i$. But $av_(D_i) s = t_(n_i)<gamma(n_i)<=d(n_(i+1))/4$, so by Markov at most one quarter of this proposal lies above its cap. The exposure of the seed trial is therefore at least $1/2$. At all sufficiently late levels the enumerating competitor includes this trial and the mixture includes this top proposal. The mixture exposure is then at least $1/64$, contradicting the eventual bound. No such seed can exist at any sufficiently large length, proving the first alternative. #endproof

= Related work

#cite("https://www.cs.tau.ac.il/~amnon/Papers/GST.CCC07.pdf")[Gutfreund, Shaltiel and Ta-Shma, _If NP Languages Are Hard on the Worst-Case, Then It Is Easy to Find Their Hard Instances_] (Computational Complexity 16, 2007, Theorems 1.5–1.6) distinguish a distribution tailored to a decision algorithm from one distribution defeating all algorithms. Their results include a superpolynomial sampling-time tradeoff. #cite("https://eccc.weizmann.ac.il/report/2011/167/download/")[Vereshchagin, _Improving on Gutfreund, Shaltiel, and Ta-Shma's paper_ ] (ECCC TR11-167, §2, Theorem 3) treats search and obtains failure close to one with a sampler not required to output exactly the input parameter's length. Failure on a satisfiable instance does not supply an independent public witness finder.

#cite("https://conference.iiis.tsinghua.edu.cn/ICS2010/content/paper/Paper_23.pdf")[Bogdanov, Talwar and Wan, _Hard Instances for Satisfiability and Quasi-one-way Functions_] (ICS 2010, Theorems 1–3 and §3) use tests on shorter inputs and a recursive chain to generate hard instance–witness pairs. Their deterministic pair generator can be replayed. A randomized generator may have access to information that is hard to recover from the instance: for example, the generator of an inversion circuit for a random image knows a preimage. In our construction the independent finder uses only a prefix read from the circuit to generate a fresh source instance. Lemma 3 relates its success on that source to its success on the public target.

The order of the quantifiers matters. A single fixed finder $B$ cannot beat every $F$: taking $F=B$ makes the conditional joint success $h(1-h)<=1/4$ for every input with success probability $h$.

= Formalization

The Lean development uses rational expectations. `Sampling.lean` and `Calibration.lean` prove the filter, its retry bounds and the accuracy estimates for the walk. `Transfer.lean` derives Lemma 3 from the independent-table moment identity, the pointwise competitor bound and the exceptional-table probability. `Walk.lean` proves the root bound from the local comparisons and the walk estimates. In `PublicCounterexamples.lean`, `Menu.bootstrap` proves the telescoping estimate and `Menu.dichotomy` proves the numerical dichotomy for experiments satisfying the stated calibration, mixture and clock conditions.
