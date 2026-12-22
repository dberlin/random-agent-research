# Papers and Lean proofs

Papers on complexity theory, communication, coding, and discrete optimization. Each headline result links to the manuscript or its source directory. Each paper can be compiled separately.

Some of these are quite useful or important (multi-mcsp for example, resolves a significant open question), some of these don't matter at all and were simply results proved along the way to something i was personally interested in.  
I use an auto-formalization workflow, and then those that are truly worth it, i have a few adversarial review rounds done on the formalizations.
They are listed roughly in order of how much i think anyone else would care about them.

| Headline result | PDF |
|---|---|
| [Multi-output circuit minimization is NP-complete under deterministic polynomial-time reductions.](multi-mcsp/Paper.typ) | [PDF](multi-mcsp/Paper.pdf) |
| [Bounded approximate degree multiplies up to constant factors under block composition of arbitrary partial Boolean functions.](partial-composition/) | [PDF](partial-composition/paper.pdf) |
| [Three layers of $\mathrm{MOD}_m$ gates need $n^2/(\log n)^{1.79}$ wires for the word problem of $A_5$ when each input wire reads a bounded number of letters, and $n^2/(\log n)^{2.58}$ wires for every non-solvable finite group; four layers of $\mathrm{MOD}_6$ gates compute with $27N$ wires a function for which three layers need $\Omega(N^2/\log N)$.](depth-three-wires/Paper.typ) | [PDF](depth-three-wires/Paper.pdf) |
| [A graph on $n$ vertices whose edges split into induced matchings of average size at least $n/4$ has at most $2\log_2 n+2$ of them, and at most $2\log_2 n$ if it is bipartite; both bounds are attained. For every $1<c<2$ there are graphs with $(c+o(1))\log_2 n$ induced matchings of equal size $n/4+\Theta(n/\log n)$. If every edge of a bipartite graph lies in exactly $\ell$ of $2k\ell$ induced matchings of quarter size, the hypercube $Q_k$ is the smallest such graph and there is a second family of order $3\cdot 2^{k-1}$ for every $k$; for $2\le k\le 7$, regular or not, nothing lies between these two orders, and for every $k$ the next order after $2^k$ exceeds it by a constant factor. The two smallest orders of non-bipartite graphs of average degree at least $k$ with such a cover are $16$ and $24$ for $k=5$, and $64$ and $96$ for $k=7$. For $k\ge 6$ a subgraph of minimum degree six of a $k$-regular such graph is a $6$-cube or has at least $96$ vertices, and $96$ occurs.](induced-matching-covers/Paper.typ) | [PDF](induced-matching-covers/Paper.pdf) |
| [Every read-once oblivious algebraic branching program computing the $d\times d$ determinant after an invertible affine change of variables has width $\Omega(2^d/\sqrt d)$ in every variable order, which is tight; for the $n\times n$ Pfaffian the tight width is $\Theta(\phi^n/\sqrt n)$, $\phi$ the golden ratio.](determinant-orbit-roabp/) | [PDF](determinant-orbit-roabp/paper.pdf) |
| [Polynomial-size nondeterministic branching programs need $\Omega(n\log\log n/(\log\log\log n)^2)$ bit tests for primality.](growing-budget/) | [PDF](growing-budget/paper.pdf) |
| [Every consistent system of $r$ fixed-degree equations over $\mathrm{GF}(2)$ on a truth table of length $r^{O(1)}$ has a solution computed by an $O(r/\log r)$-gate circuit.](polynomial-probes/Paper.typ) | [PDF](polynomial-probes/Paper.pdf) |
| [Three layers of $\mathrm{MOD}_6$ gates compute one bit of a product of $n$ elements of the solvable group $S_4$ with $n^2+3n$ wires, and three layers of $\mathrm{MOD}_m$ gates need $n^2/2^{O(\sqrt{\log n})}$ wires for every property of the product that is not constant on some coset of the Klein four-group.](solvable-wires/Paper.typ) | [PDF](solvable-wires/Paper.pdf) |
| [A partition of the Boolean cube into $m$ subcubes can be searched by a decision tree with at most $e^2m^{(\ln m)/2}$ leaves, so a Hitting refutation of size $m$ gives a tree-like Resolution refutation of size $m^{O(\log m)}$.](subcube-partition-search/Paper.typ) | [PDF](subcube-partition-search/Paper.pdf) |
| [There is a recursive oracle relative to which $\mathrm{EXP}=\mathrm{ZPP}=\mathrm{LWPP}$ while $\mathrm{LPWPP}$ is strictly smaller, $\mathrm{Mod}_m\mathrm{P}=\mathrm{EXP}$ exactly when $m$ is not a prime power, and exact quantum circuits with gates depending on the input length decide a language outside $\mathrm{LPWPP}$.](lwpp-oracle/Paper.typ) | [PDF](lwpp-oracle/Paper.pdf) |
| [Subexponential lists do not increase the zero-error feedback capacity of the adversarial Z-channel over unique decoding.](feedback-converse/Paper.typ) | [PDF](feedback-converse/Paper.pdf) |
| [For causal permutations of biased bits at the erasure threshold, the same survival coefficient determines the logarithmic correction to minimum relative entropy and the leading term of maximum overlap.](critical-overlap/) | [PDF](critical-overlap/paper.pdf) |
| [For biased bits erased at the entropy threshold, the minimum divergence from erased fair bits over causal encoders with $W$ states is $\Theta(\sqrt n+n/(1+\log W))$.](critical-memory/) | [PDF](critical-memory/paper.pdf) |
| [Facet recognition is DP-complete for correlation and complete-graph cut polytopes. Six coefficient values suffice in correlation coordinates.](correlation-facets/) | [PDF](correlation-facets/paper.pdf) |
| [For $n\le s\le n^c$ with fixed $c$ and $1\le g\le K\le 2^{\lfloor n/4\rfloor}$, distinguishing at most $K$ errors from at least $K+g$ errors in the best $s$-gate fit to an $n$-input truth table takes $\min\{K,(K/g)^2\}$ bits in one lexicographic pass, up to factors polynomial in $n$.](noisy-distance/Paper.typ) | [PDF](noisy-distance/Paper.pdf) |
| [Both colors of one balanced Boolean family of degree at most five require exponential-size nondeterministic branching programs at every fixed linear deadline.](boolean-transfer/) | [PDF](boolean-transfer/paper.pdf) |
| [For one efficient Boolean family with certificate complexity $K\le N^{1/2+\varepsilon}$, search at $K$ characterizes heuristic schemes for all of DistNP. At $K+1$, eventual or infinitely-often success characterizes the absence of infinitely-often or ordinary one-way functions, respectively. At $K+2$, deterministic search always succeeds.](adjacent-budgets/Paper.typ) | [PDF](adjacent-budgets/Paper.pdf) |
| [Redirecting one wire can make Resolution proofs exponentially longer without changing any wire’s function. Every clause is indispensable in both encodings.](wire-criticality/Paper.typ) | [PDF](wire-criticality/Paper.pdf) |
| [Common zeros of degree-$d$ Boolean polynomials at density $2^{-a}$ shatter at least $n-O_d(a)$ coordinates, and at least $n-9a$ for quadratics.](repair-coordinates/) | [PDF](repair-coordinates/paper.pdf) |
| [Any binary formula combining $n$ points in three dimensions by Minkowski sums and convex hulls of unions has only polynomially many vertices.](cut-separators/) | [PDF](cut-separators/paper.pdf) |
| [Finding a word missing from $N$ aligned XORs costs $\Theta_s(\sqrt N)$ qubits for fixed success $1/2<s<1$, even with prior entanglement.](xor-avoid/papers/MissingWord.md) | [PDF](xor-avoid/papers/MissingWord.pdf) |
| [With queries of VC dimension at most $d$, exact nondeterministic disjointness and bounded-error randomized inner product both cost $\Theta(n/d)$.](vc-communication/Paper.typ) | [PDF](vc-communication/Paper.pdf) |
| [Outside the success set of one polynomial-space martingale, $\Sigma_k^P$ and $\Pi_k^P$ each contain a tally language immune to the other for every $k\ge1$.](oracle-immunity/Paper.typ) | [PDF](oracle-immunity/Paper.pdf) |
| [Linear-time nondeterministic branching programs for primality require exponential size, even with unboundedly many witnesses.](linear-semantic-bounds/) | [PDF](linear-semantic-bounds/paper.pdf) |
| [If $\mathrm{NP}\ne\mathrm{RP}$, for every randomized polynomial-time CircuitSAT solver and integer $c\ge1$ there is an efficient sampler on which an independent efficient finder succeeds while the solver fails with probability at least $1-n^{-c}$ infinitely often.](public-counterexamples/Paper.typ) | [PDF](public-counterexamples/Paper.pdf) |
| [Reducing negative mass in a signed table is NP-hard even with one negative count and pairwise marginal errors up to $\alpha$ times the mass removed for any fixed $0\le\alpha<1$.](signed-repair/) | [PDF](signed-repair/paper.pdf) |
| [For every oracle from $n$ to $n+1$ bits, the least key of a polynomial-time comparable order on $2n+O(\log n)$-bit keys encodes a missing output.](linear-avoid/Paper.typ) | [PDF](linear-avoid/Paper.pdf) |
| [For $p>d\ge3$, the fewest pair interactions needed to put the $p$-bit cube in convex position in $\mathbb R^d$ are attained by $d-1$ balanced blocks.](cube-interactions/) | [PDF](cube-interactions/paper.pdf) |
| [Any two unsatisfiable CNFs transfer their Resolution lengths, up to additive linear overhead, to minimally unsatisfiable formulas differing in one literal. The fewest corresponding deletions that distinguish their model sets equal the smaller minimum violation count of the inputs.](minimal-neighbors/Paper.typ) | [PDF](minimal-neighbors/Paper.pdf) |
| [All $2^n$ cuts can win uniquely in a two-parameter source-sink monotone network with $O(n)$ bits per datum. This order is optimal.](linear-cut-data/) | [PDF](linear-cut-data/paper.pdf) |
| [With fixed sink capacities and two linear source parameters sharing a direction of strict increase, making every cut uniquely optimal somewhere forces $\Omega(n^2)$ fixed integer internal capacities to use $\Omega(n)$ bits each.](cut-capacity-tail/) | [PDF](cut-capacity-tail/paper.pdf) |
| [Bounded-error randomized branching programs with sublinear space need superlinear query time for both small-divisor detection and primality.](randomized-divisor-bounds/) | [PDF](randomized-divisor-bounds/paper.pdf) |
| [Given normalized residual entropy at least $\lambda$, within $O(\delta^{-1}\log(1/\lambda)+1)$ available retention doublings some maximizing label tuple has conditional total correlation at most $\delta$ times its residual entropy, regardless of the number of tuples.](restriction-envelope/Paper.typ) | [PDF](restriction-envelope/Paper.pdf) |
| [Polynomial-size nondeterministic branching programs accepting a constant fraction of $(m+1)$-bit primes in linear time also accept at least $2^m/m^{O(1)}$ composites by the same deadline.](local-acceptance/Paper.typ) | [PDF](local-acceptance/Paper.pdf) |
| [For $n=O(\log s)$, the number of $n$-variable Boolean functions computable with at most $s$ binary gates is at most $2^{s\log_2 s+1.806s+o(s)}$.](semantic-circuit-compression/SemanticCircuitCompression.md) | [PDF](semantic-circuit-compression/paper.pdf) |
| [For biased bits under erasures or substitutions, the third likelihood moment grows exponentially with a running count but stays bounded with full history over an explicit noise interval.](count-erasure/) | [PDF](count-erasure/paper.pdf) |
| [Every key in the first $2^{-k}$ fraction of one succinct order yields the same truth table of length $b=\Theta(k)$ requiring more than $b/\log b$ gates.](rank-prefixes/Paper.typ) | [PDF](rank-prefixes/Paper.pdf) |
| [Range avoidance with polynomial key length and query budgets requires $R\ge n/10-O(\log n)$ joint rounds, with $\liminf R/n\ge(\ln 2)/5$.](linear-depth/papers/LinearDepth.md) | [PDF](linear-depth/papers/LinearDepth.pdf) |
| [Bounded divisibility requires $\Omega(n^2/\log n)$ formula leaves and $\Omega(n^2/\log^2 n)$ deterministic branching program nodes. Both bounded divisibility and primality have exponential approximate rank across every balanced partition.](divisor-profiles/) | [PDF](divisor-profiles/paper.pdf) |
| [For inverse-polynomial success on products of random $b$-bit primes, approximate recovery with $t$ adaptive parity queries per bit needs $\Omega_\delta(b\log(t+2)/(t+1))-O(\log b)$ shared bits. Exact recovery needs at least $1.1942b-O(\log b)$ AND gates even with free XOR and negation.](shared-summaries/) | [PDF](shared-summaries/paper.pdf) |
| [Approximate recovery of either random $b$-bit prime factor with inverse-polynomial success requires $b^{8/7-o(1)}$ threshold wires at depth three and $b^{4/3-o(1)}$ at depth two.](threshold-wire-bounds/) | [PDF](threshold-wire-bounds/paper.pdf) |
| [A distribution on $X/2\le x<X$ puts $1-O((\log X)^{-3})$ mass on multiples of one prescribed prime near $\sqrt X$ while matching uniform residues exactly for every modulus up to $2^{-16}\sqrt X/(\log_2 X)^3$.](residue-matching/) | [PDF](residue-matching/paper.pdf) |
| [Adaptive deterministic branching programs separating balanced semiprimes from integers with small divisors require exponential size even when only required acceptances have a linear deadline.](adaptive-divisor-bounds/) | [PDF](adaptive-divisor-bounds/paper.pdf) |
| [If the winning key’s private affine queries have rank at most $t$, a restriction of codimension at most $42t^2$ fixes both the winner and its transcript.](affine-orders/Paper.typ) | [PDF](affine-orders/Paper.pdf) |
| [Computing the second-lowest bit of the least prime factor in linear time requires exponential-size deterministic branching programs even on squarefree inputs congruent to $1$ modulo $4$.](least-prime-bit-bounds/) | [PDF](least-prime-bit-bounds/paper.pdf) |
| [Approximating the $\lfloor n^{1/3}\rfloor$-bit factor of a random $n$-bit semiprime with constant advantage requires $\exp(\Omega(n^{1/(6(d-1))}))$ gates in depth-$d$ $\mathrm{AC}^0[p]$ even for success probability $2^{-n^{1/6}}$.](modular-factor-bounds/) | [PDF](modular-factor-bounds/paper.pdf) |
| [Distinct ordered threshold queries attain the feedback rate under adversarial false negatives with a list no longer than the number of queries.](ordered-thresholds/Paper.typ) | [PDF](ordered-thresholds/Paper.pdf) |
| [Even when a fixed-depth threshold circuit chooses which $t>0$ bits of a random $b$-bit prime factor to predict, getting $t/2+\sqrt{b^\alpha t}$ right with inverse-polynomial probability requires superlinear wires for fixed $0<\alpha<1$.](aligned-cell-sieve/) | [PDF](aligned-cell-sieve/paper.pdf) |
| [Randomized rectangle orders with $T$ records and overlap $B$ need $B\log^2(2T/B)=\Omega(N)$ to find a missing XOR word with fixed success above one half.](overlap-orders/papers/OverlapOrders.md) | [PDF](overlap-orders/papers/OverlapOrders.pdf) |
| [On almost every prime, every accepting path in a sufficiently small nondeterministic primality program has quadratically many overlapping read spans, with no time limit.](read-span-bounds/) | [PDF](read-span-bounds/paper.pdf) |
| [For XOR range avoidance with any $k\ge2$ parties, $m$ key bits and $t$ private communication bits for the winner must satisfy $2N\le(m+t)(m+t+1)$.](rectangle-orders/Paper.typ) | [PDF](rectangle-orders/Paper.pdf) |
| [Constant-round range avoidance with polynomial query budgets requires at least $2^{n/2}/\operatorname{poly}(n)$ key bits.](joint-probes/papers/JointProbes.md) | [PDF](joint-probes/papers/JointProbes.pdf) |
| [Randomized one-head, one-tape machines need quadratic time to approximate either balanced prime factor with inverse-polynomial success, even with unordered, locally framed output.](tape-crossings/) | [PDF](tape-crossings/paper.pdf) |
| [For some $c>0$, nondeterministic primality requires exponential branching program size at $(1+c)n$ tests. At any linear deadline, size trades off against acceptance density and the number of read-count vectors.](semantic-primality/) | [PDF](semantic-primality/paper.pdf) |
| [When each key queries the table before learning its rival, the winning key for range avoidance must read $\Omega(N^{1/3})$ distinct rows in the worst case.](separate-probes/papers/SeparateProbes.md) | [PDF](separate-probes/papers/SeparateProbes.pdf) |

## Reproduction

Run the command for the paper’s source format, from the directory containing the source. References are included in each manuscript.

| Source | Command | Output |
|---|---|---|
| `main.tex` | [Tectonic](https://tectonic-typesetting.github.io/): `tectonic main.tex` | `main.pdf` (distributed as `paper.pdf`) |
| Named `.tex` file in `papers/` | `tectonic JointProbes.tex`, for example | `JointProbes.pdf` |
| `Paper.typ` | [Typst](https://typst.app/): `typst compile Paper.typ` | `Paper.pdf` |

For Lean, install [Elan](https://lean-lang.org/install/) and Git. Run `lake build` in the project directory containing `lakefile.toml`. In projects using Mathlib, run `lake exe cache get` first to download precompiled dependencies. For example:

```sh
cd read-span-bounds
lake exe cache get
lake build
```

Each project specifies its own Lean version. `affine-orders` imports `separate-probes`, and `linear-depth` imports `joint-probes`. The `boolean-transfer`, `linear-semantic-bounds`, `local-acceptance`, `read-span-bounds` and `shared-summaries` proofs import `growing-budget`, which imports `restriction-envelope`. `semantic-primality` imports `linear-semantic-bounds`. `wire-criticality` imports the Resolution calculus from `minimal-neighbors`. `multi-mcsp` imports the polynomial-clock machine and tableau proof from `signed-repair`. Lake builds these dependencies automatically in a checkout of the collection.

For `multi-mcsp`, Lean proves membership and hardness for the same polynomial-clock one-tape NP class. It verifies the deterministic one-tape reduction, including every output bit, and proves the equivalence with polynomially bounded word-machine verification.

Additional Lean projects: [Isolation threshold](isolation-threshold/), [Projected quadratic counting](projected-quadratic-counting/) and [Supplementary sources](supplement/).
