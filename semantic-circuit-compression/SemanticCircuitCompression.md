# Counting binary circuits with at most $s$ gates in $s\log_2 s+1.806s+o(s)$ bits

[PDF](paper.pdf) · [LaTeX](main.tex) · [OrderedCount.lean](OrderedCount.lean) · [GraphOrder.lean](GraphOrder.lean)

## Abstract

Let $M(n,s)$ count the Boolean functions of $n$ variables computable with at most $s$ gates over the full binary basis. For $n=O(\log s)$ we prove $\log_2 M(n,s)\le s\log_2 s+1.806s+o(s)$. The stack-program count of Frandsen and Miltersen [1] gives $(s+1)(7+\log_2(n+s))$ bits. Counting ordered descriptions and removing the order of the two inputs of each gate gives a linear coefficient $\log_2(10/e)$. We reduce this coefficient by more than $0.073$ by excluding a local configuration in minimum circuits. The descriptions admit a decoder running in time polynomial in the truth-table length $N=2^n$. For all sufficiently large $n$, its $N-1$ input bits suffice to cover every function of circuit size at most $\lfloor N/(n-\log_2 n+1.806)\rfloor$.

## 1. Circuits and local normalization

Two descriptions of the same circuit may differ in the order of the input wires at many gates. After accounting for these permutations, we ask how many descriptions can still be discarded by choosing a different circuit for the same function. We exclude a pair of adjacent AND gates with a prescribed pattern of signs. The saving comes from the frequency of the forbidden configuration in the count of descriptions. All logarithms are binary unless written $\ln$.

Let $M(n,s)$ count the distinct one-output Boolean functions of $n\ge 1$ named inputs computable by at most $s$ gates over the full binary basis $B_2$. Gates have unit cost, input wires are free, and fanout is unrestricted. Define

$$
a=\tfrac12\ln(125/104),\qquad
\delta=\frac{a/2-a^2/8}{\ln 2},\qquad
c=\log_2(10/e)-\delta.
$$

For $s\to\infty$ and $n=O(\log s)$, the bound derived below is

$$
\boxed{\log_2 M(n,s)\le s\log_2s+c s+o(s).}
$$

Here $\delta>0.064$ and $c<1.815$. Without the rewrite the same count gives $\log_2(10/e)$ in place of $c$. Conditioning first on the types of the gates reduces the coefficient below $1.806$ (Section 8).

For $N=2^n$ the bound gives, for all sufficiently large $n$, a uniform decoder from $N-1$ bits covering the truth tables of all functions of circuit size at most

$$
\left\lfloor\frac{2^n}{n-\log_2 n+1.815}\right\rfloor.
$$

Its running time is polynomial in the truth-table length $N$. Section 6 explains how to decode without deciding functional equivalence. The counting argument also shows that a fraction tending to one of all truth tables require more gates than this cutoff.

**Circuit convention.**

Work with a rooted directed acyclic graph. Remove unused gates. Push complements into the functions of their consumers, recording one output polarity. A genuinely two-input Boolean function is either XOR up to complementation or has a unique exceptional input pair, so up to complementation it is an AND of signed inputs. Thus for a pair of distinct predecessors there are five types: XOR and the four AND sign patterns. Signs refer to the particular wires, not to arbitrary names of ports. Edges are directed from a signal to its consumer.

Constants, unary functions and gates with repeated predecessors can be eliminated or absorbed into consumers. Allow constants and signed projections as zero-gate outputs; there are $2n+2$ such functions. This convention only enlarges the counted class if a model charges for a standalone inversion or constant. For a nontrivial output the final polarity can be absorbed into the last full-basis gate. Choose a minimum-size circuit in this normalized model. It has no duplicated typed predecessor pair, since identical gates could be merged. All gates reach the output.

Call an AND with two positive inputs $P$ and an AND with at least one negative input $B$. There is one $P$ label, three $B$ labels, and one XOR label.

## 2. A forbidden pattern with no loss of coverage

**Lemma 1.** Every function has a minimum normalized circuit in which no $P$ gate consumes the output of a $B$ gate of fanout one.

**Proof.** Mark an edge if its source is a fanout-one AND and its target is an AND using that source positively. The AND gates connected by marked edges form trees oriented toward their roots: each nonroot has a unique outgoing edge, and acyclicity excludes cycles. In a component the only signal allowed to leave is its root. Flatten each such tree into a conjunction of its signed boundary signals, preserving all occurrences and signs.

In a minimum circuit a boundary signal cannot occur twice within a flattened tree. Equal signs permit an idempotent deletion; opposite signs yield a constant. Either simplification reduces the gate count. Rebuild the conjunction as a left-associated chain, positive boundary literals first, negative ones last. It has the original number of gates. Replacing a component is acyclic because its only external output is its root and all its boundary inputs precede that root. External uses and signs are unchanged. Any newly duplicated gate could be merged, contradicting minimality.

Every positive use of a fanout-one AND by an AND is internal to such a rebuilt component: boundary edges retain their prior source fanout and sign. In a chain, once a negative literal has entered, every later step appends a negative literal. Thus a $B$ gate on a marked edge cannot next feed a $P$ gate. This proves the lemma. $\square$

For example, $(u\land\neg v)\land w$ can be replaced by $(u\land w)\land\neg v$ when no other consumer needs the intermediate value. The proof makes no assumption that *every* circuit contains many opportunities to rewrite.

## 3. Counting ordered descriptions

Let $R(n,s)$ be the number of isomorphism classes, fixing input names, of live normalized graphs with exactly $s\ge 1$ gates, distinct predecessors at each gate, no duplicates, and the forbidden pattern absent. They need not be globally minimum. Include the output polarity. Section 2 gives

$$M(n,s)\le 2n+2+\sum_{u=1}^s R(n,u).$$

Order both incoming wires independently at every gate. There are exactly $2^s$ ordered descriptions per unordered graph: all inputs are fixed, and induction on depth fixes every gate under any automorphism because typed predecessor pairs are unique. The forbidden pattern is invariant under reordering. This rigidity argument applies to the reduced graphs, not to arbitrary labeled graphs.

Visit the output in depth-first order. At the first visit to a gate, expand its two children, then emit the gate in postorder. Write a leaf for an input or a gate already computed. Acyclicity prevents references to ancestors. This produces an ordered full binary tree with $s$ internal nodes and $s+1$ leaves, and a reference at each leaf. The description recovers the ordered graph by evaluating the postorder instructions with a stack and keeping all prior gate results. There are $C_s=\binom{2s}{s}/(s+1)$ possible tree shapes.

Number gates in postorder from 1 to $s$. A leaf with $j$ preceding leaves can refer only to a primary input or a previous gate with ID at most $j$: no more than $j$ binary operations can already have been performed. Deliberately enlarge the available set to all $n+j$ choices. For a fixed shape sample these references independently and uniformly for $j=0,\ldots,s$. Independently choose a uniform one of the five gate types at each internal node. Some descriptions are impossible or redundant. They are allowed in the ambient count but never needed to represent a valid graph.

Without the forbidden-pattern restriction, this gives the upper bound

$$2 C_s\,5^s\,2^{-s}\prod_{j=0}^s(n+j).$$

The leading 2 is the output bit. We next bound the fraction of the ambient count needed for the restricted graphs.

## 4. Suppression from the forbidden pattern

Let $U$ be the number of nonroot gate IDs never chosen by a reference leaf. On a valid drawing these gates have exactly one consumer, their tree parent. For $1\le i<s$,

$$
\Pr(i\text{ never referenced})=\prod_{j=i}^s\left(1-\frac1{n+j}\right)=\frac{n+i-1}{n+s}.
$$

Therefore

$$
\mu=\mathbb E U=\frac{(s-1)(2n+s-2)}{2(n+s)}\ge s/2-1.
$$

Fix the shape and references. If the references are impossible, there are zero valid descriptions. Otherwise impose only the forbidden-pair checks on the $U$ indicated tree edges. Do **not** condition the random labels on the absence of duplicate gates or any other global simplicity test; ignoring such tests only enlarges the bound.

In a child subtree conditioned to pass its internal checks, the root has probability at least $3/5$ of type $B$: at that root the only possibly forbidden type is $P$. The two child subtrees use disjoint sets of independent gate labels for these tree checks, even when reference leaves point outside the subtrees. With $j=0,1,2$ checked children, the conditional survival factor at a parent is at most

$$
1-\tfrac15(1-(2/5)^j)\quad=\quad 1,\quad 22/25,\quad 104/125
$$

respectively. This follows by first conditioning only on the children passing their own subtree checks, before choosing the parent label. Since $(22/25)^2\le104/125$, each factor is at most $e^{-aj}$. Multiplying recursively bounds survival by $e^{-aU}$.

Changing one leaf reference changes $U$ by at most one. Losing the last occurrence of one ID and adding the first occurrence of another have opposite effects. Reveal the $s+1$ independent references in order and take the martingale of conditional expectations of $U$. Each difference, conditionally on the past, is centered and lies in an interval of length at most one, by coupling identical future draws. Hoeffding's lemma bounds its conditional exponential moment at $-a$ by $e^{a^2/8}$. Iteration yields

$$
\mathbb E e^{-aU}\le \exp\left(-a\mu+(s+1)a^2/8\right).
$$

Combining the estimates gives a finite bound with no asymptotic constants hidden:

$$
\boxed{R(n,s)\le 2 C_s 5^s 2^{-s}\prod_{j=0}^s(n+j)\,
\exp\left(-a\frac{(s-1)(2n+s-2)}{2(n+s)}+\frac{s+1}{8}a^2\right).}
$$

## 5. Consequences for truth tables

Use $C_s\le4^s$ and $\mu\ge s/2-1$. The bound becomes at most a constant times $(10\,2^{-\delta})^s\prod_{j=0}^s(n+j)$. This majorant is increasing, so summing through size $s$ costs only $O(\log s)$ bits. For $n=O(\log s)$,

$$
\log_2\prod_{j=0}^s(n+j)=\log_2(s!)+O(n\log(n+s))
=s\log_2s-(\log_2e)s+o(s).
$$

This proves the stated coefficient for the number of representatives as well as for $M$. For any constant $c'>c$, take $s=\lfloor N/(n-\log_2 n+c')\rfloor$. Then $\log_2s=n-\log_2n+o(1)$, so the logarithm of the cumulative representative count is at most $N-(c'-c+o(1))s$. This is eventually less than $N-1$, in particular for $c'=1.815$. It also implies that at most a $2^{-\Omega(s)}$ fraction of truth tables have size at most that cutoff. The term $1.815$ is a safe rounding, not an optimality assertion.

## 6. Why an efficient decoder exists

Counting functions does not by itself give an efficient decoder. Instead rank the **restricted graph syntax** of Section 3, allowing distinct graphs for the same function. Here is a finite-state counting procedure with polynomially many states in $n+s$.

Assign depth zero to inputs and depth $1+\max$ of the predecessor depths to each gate. Construct one depth layer at a time, canonically ordering new gates by their pair of predecessor IDs and their type. Each pair is considered only at depth one above its deeper endpoint. Thus any gate created at that step is new, and the generation order does not depend on a topological labeling supplied in the code.

Count the external output as one use. At birth, each $B$ chooses one of two obligations: $X$ (exactly one use, not by a $P$ gate) or $R_2$ (at least two uses). Every other gate starts in $R_1$. An $R_j$ needs at least $j$ more uses; a use reduces $j$ down to a minimum of zero. $R_0$ remains available. An $X$ vertex disappears after its only use. Inputs begin as $R_0$. A completed live graph forces all the birth choices uniquely. A $B$ used only at the output is $X$ and its use there is unrestricted.

At a layer, visit each pair of active distinct vertices with at least one endpoint in the latest layer. For each pair, choose a subset of the five types, at most one of each, assigning the birth obligations of each chosen type. If $h$ gates are chosen, both endpoints incur $h$ uses. Reject an overused $X$ or a $P$ consuming an $X$. Do not allow newborn gates as endpoints until the next layer. Require a nonempty new layer. Sort the newborns and assign canonical IDs. Stop at the requested size only with one latest vertex, in state $R_1$ or $X$, and all older remaining vertices in $R_0$. Use that vertex as output, in either polarity. This forces every nonroot gate to have a successor, hence a path to the output. Handle zero-gate outputs separately.

**Counting by states, rather than graphs.** Keep counts by obligation for older vertices, latest vertices still to be processed as pivots, and processed pivots frozen until the layer ends. For each latest pivot, visit its possible partners among the older and still-unprocessed latest vertices in a deterministic order. Split the partner pools into visited and unvisited counts for that pivot so a changed obligation cannot cause a second visit. When the pivot is done, reunite the two pools and freeze the pivot if still available. An exhausted $X$ can be skipped because all its remaining choices are forced empty. Track newborn counts by obligation, the remaining gate budget and finite control. All these are a constant number of counters bounded by $n+s$. No multiplicity is charged to choosing a pivot or partner; fix one concrete order within each pool, such as increasing ID. Any sign pattern relative to the ordered endpoints is converted to the canonical order when stored.

The number of continuations depends only on these counts: no pending pair has been used in an earlier layer, and within a pivot the visited split records precisely which pairs are no longer eligible. Matching vertices within each pool gives the same legal type and obligation choices for the next pair. The transition changes counts in the same way, irrespective of the names of the matched vertices. Induction on the remaining traversal establishes equality of continuation counts. Birth order cannot impose an extra restriction since every newborn participates only in later layers. Conversely, a completed graph recovers its depth layers, canonical IDs, forced birth obligations and every pair choice, including omitted choices. This gives one path per restricted graph up to input-fixing isomorphism, not one path per assignment of arbitrary gate names.

Memoize completion counts. Each path has polynomial length (at most $s$ layers, each with at most $(n+s)^2$ pairs), the branching per pair is bounded by a constant, and counts can be capped at $2^N$. To decode a rank, subtract counts of preceding branches until finding its branch; keep the actual vertices only for this one path. Evaluate the resulting circuit on all $N$ inputs. For example, take the largest cumulative size cutoff up to $N$ fitting $2^{N-1}$ ranks, using the exact counting procedure with saturation. Unused ranks return zero. If even the zero-gate list does not fit, use the constant-zero decoder at those finitely many lengths. This avoids computing any transcendental cutoff in the decoder. All operations take polynomial time in $N$; the claim concerns existence, not a practical exponent.

## 7. Comparison with earlier counts

Frandsen and Miltersen [1] count stack programs and discuss the effect of reordering inputs. Here the inputs retain their names. We divide out the two wire orders at each gate and then use a constraint on adjacent gate labels. The count includes a representative of every function in the class, but may still include several representatives of one function.

Lozhkin and Shiganov [2] study the effect of fanout on synthesis. Comparisons of lower-order terms also depend on the gate basis [3]. In the full binary basis, the relative correction $(\log_2 n-O(1))/n$ in [4, 5] leaves the additive constant in the denominator unspecified. The local restriction affects this constant, while preserving the leading Shannon term.

**Finite counts in Lean.** The companion files prove finite counts for reference assignments and gate labels, rigidity under wire ordering, and an upper bound for ordered descriptions summed over tree shapes. The last bound counts both wire orders; Section 3 uses the quotient by these orders.

## 8. Conditioning on gate types


To improve the coefficient in Section 5, keep the same enlarged independent reference draws and fix a tree shape. Define $p_i=(n+i-1)/(n+s)$ for each nonroot gate. Write $H_i$ for the event that at least one reference leaf names gate $i$. For every set $J$ of gate IDs,

$$
\Pr\bigl(\bigcap_{i\in J}H_i\bigr)\le\prod_{i\in J}(1-p_i).
$$

Indeed, conditioning on $H_i^c$ is implemented by redrawing every reference to $i$ independently from that draw's remaining allowed options. This never erases a hit on another ID. Thus the probability of hitting all IDs in $J\setminus\{i\}$ can only increase under this conditioning, and can only decrease under conditioning on $H_i$. Induction on $|J|$ gives the inequality.

Fix the gate labels before drawing references. Each tree edge from a $B$ to a $P$ requires a hit on the child ID. Otherwise the circuit is either invalid or forbidden. The inequality therefore bounds the valid fraction from above by a surrogate experiment in which each child $i$ has an independent check flag of probability $p_i$, and a flagged $B$-to-$P$ edge is rejected. This replaces only a probability bound; the true hit events are not assumed independent.

Repeat the subtree argument of Section 4. With child flag probabilities $p,q$ (zero for reference leaves), each child is conditionally a $B$ with probability at least $3/5$ if it is a gate, and its own flag is independent of the checks inside its subtree. The local factor is bounded by

$$
\frac45+\frac15(1-3p/5)(1-3q/5)
\le \sqrt{h(p)h(q)},\qquad h(x)=1-0.24x+0.072x^2,
$$

by Cauchy–Schwarz. Each nonroot gate now contributes one factor $\sqrt{h(p_i)}$. For $n=O(\log s)$ the normalized sum of the logarithms is a Riemann sum, so the asymptotic saving in bits per gate is at least

$$
-\frac{1}{2\ln 2}\int_0^1\ln h(x)\,dx
\ \ge\ \frac{1}{2\ln 2}\int_0^1\left(v(x)+\tfrac12 v(x)^2\right)dx
=\frac{0.0508992}{\ln 2},\qquad v(x)=1-h(x).
$$

Here $0\le v(x)<1$ and $-\ln(1-v)\ge v+v^2/2$. To sum through $s$, note that $p_i\ge i/s-O(1/s)$ for $n\ge1$ and $h$ decreases on $[0,1]$. Thus the same exponential estimate holds as an upper bound at every intermediate size with a uniform constant in the exponent, by the bounded derivative of $\ln h$. The cumulative-count argument of Section 5 then applies. This gives a coefficient below $1.806$ and the corresponding eventual cutoff with $1.806$ in place of $1.815$, without modifying the decoder.

## References

1. [Frandsen and Miltersen, *Reviewing Bounds on the Circuit Size of the Hardest Functions*, §2](https://www.brics.dk/RS/05/9/BRICS-RS-05-9.pdf).
2. [Lozhkin and Shiganov, *On a Modification of Lupanov’s Method with More Uniform Distribution of Fan-out*, pp. 2–3](https://eccc.weizmann.ac.il/report/2011/130/download/).
3. [Lozhkin, *Refined bounds on Shannon’s function for complexity of circuits of some classes*](https://library.keldysh.ru/mvk.asp?id=2023-168&lg=e).
4. [Lozhkin (2022), pp. 145–146, equations (5)–(7)](https://web.vu.lt/mif/s.jukna/boolean/Lozhkin-survey.pdf#page=2).
5. [Sergeev, chapter 3, p. 38](https://igorssergeev.github.io/papers/S-book_eng_300926.pdf#page=38).

## Reproduction

Run `tectonic main.tex` to typeset the paper. The two Lean projects have independent pins. For the original standard-library finite counting proofs, run this in `semantic-circuit-compression/`:

```sh
.toolchain/lean-4.24.0-windows/bin/lake.exe --wfail build
```

For the Lean 4.35.0 and Mathlib project, run this in `semantic-circuit-compression/Complete/` with the shared local package cache:

```sh
../../supplement/.toolchain/lean-4.35.0-windows/bin/lake.exe --packages=E:/sources/papersandlean/.lake/local.json --wfail build
```

On a fresh checkout with Elan, use `lake --wfail build` in the corresponding directory, running `lake exe cache get` first in `Complete/`.

The nested project proves the rounded bounds by an alternative code. It expands the larger remaining dependency cone first, uses a triangular rank for disjoint equal-size cones, and gives late references wider intervals to pay for repeated uses. This avoids testing functional equivalence and does not require independence of the hit events. See `BinaryBound.function_count` in [Headline.lean](Complete/Headline.lean) and `BinaryBound.uniform_decoder` in [Uniform.lean](Complete/Uniform.lean). The cost is for the explicit bounded-word evaluation model in [Work.lean](Complete/Work.lean) and [Uniform.lean](Complete/Uniform.lean), with a cubic bit charge per word operation, not a measurement of the Lean runtime.
