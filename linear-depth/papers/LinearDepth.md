# Range avoidance with polynomial keys and probes requires $n/10-O(\log n)$ joint rounds

## Abstract

For a table from $n$ bits to $n+1$ bits, suppose the least key of a strict linear order must decode a value outside the range. Each key first queries the table without knowing its rival. A comparison may then use both private transcripts and further queries in parallel batches. With polynomial key length, polynomial private cost for the least key and polynomial batch width, the number $R$ of joint batches satisfies $R\ge n/10-O(\log n)$ and $\liminf R/n\ge(\ln 2)/5$.

The companion comparison bound gives $\Omega(n/\log n)$ batches by recording an entire set of changed rows at each discovery. We record one address at a time. A potential keeps every subset of later changes sufficiently unlikely under earlier comparison distributions. This gives the tradeoff $K+n(t+1)=\Omega(n\,2^{n/10-R})$ for $K$ key bits, $t$ private queries by the winner and polynomial $t$ and polynomial total joint cost per comparison.

## 1. The comparison problem

Fix a nonempty set of $M$ keys independently of the table and put $K=\lceil\log_2 M\rceil$. For each table of $N=2^n$ rows with $(n+1)$-bit entries, the keys must form a strict linear order. A key first reads rows privately, without the identity of its rival. A comparison of two keys may use their transcripts and up to $s$ further row queries in $R$ adaptive batches. The addresses of a batch are fixed before any of its answers arrive. The least key must privately decode a missing value. Its private run, including decoding, takes at most $t$ queries; other private runs must terminate. The algorithms are deterministic and otherwise unrestricted. All logarithms below are binary unless indicated.

**Theorem 1.** For $s,t$ bounded by polynomials in $n$ and $R\ge 1$, for all sufficiently large $n$,

$$
K+n(t+1)\ge\Omega\bigl(n\,2^{n/10-R}\bigr).
$$

Consequently polynomial key length requires $R\ge n/10-O(\log n)$. Polynomial batch width instead of polynomial total joint queries suffices for this consequence.

Korten and Pitassi [1, Theorem 1] reduce ordinary range avoidance to the linear ordering principle. For stretch from $n$ to $2n$ bits their forest has depth $D=2^{n+1}-1$. To compare nodes they locate a least common ancestor by binary search, using $O(\log D)=O(n)$ predecessor steps [1, Lemmas 11–12]. These are steps on the constructed forest, not single queries to the original table. Here comparisons may use any representation of the order. For polynomial key and query budgets, the comparison bound [2, Theorem 1] gives $R=\Omega(n/\log n)$ by recording whole patches of changed rows. At constant depth it gives the stronger key-length lower bound $2^{n/2}/\operatorname{poly}(n)$. To obtain a linear bound on rounds we instead control the probability of hitting each subset of a patch and record only the addresses discovered. Korten [3, Theorem 3] measures a different depth: the number of adaptive phases needed to evaluate a second avoidance instance in a stretch amplification reduction.

## 2. The stage game and the pooling lemma

We use the game of [2, Sections 2–3] with extra constraints on records and their distributions. Assume $s\ge1$: with no joint queries the separate comparison bound [4, Corollary 2] already requires $t=\Omega(2^{n/3})$. Put

$$
q=32(s+1),\quad U=t+qs+s+1,\quad T=2^{\lfloor n/10\rfloor},\quad L=TU,\quad \delta=128L^2/N.
$$

In particular $(T+q)U\delta\le10^{-6}$ for large $n$. We perform $T$ stages. Each starts with some rows permanently fixed and a baseline $B$ extending them. A record contains a key with a private transcript that occurs when it is least on some completion, and at most $qs$ extra row assignments consistent with that transcript and the fixed rows. Let $Q(v)$ be the free rows recorded, and $D(v)$ their nonbaseline assignments, also used for the support. Both sets have size at most $U$. A plus sign on tables denotes overwriting, last patch taking precedence.

Compatible records compare on $B+D(v)+D(r)$ in a fixed public orientation. An earlier key scores one, a later key zero; equal keys and incompatible records score half. Write $W(v,r)$ for both recorded row sets together with the free joint comparison queries, omitting joint queries in the incompatible case. Thus $|W|\le3U$. The strategy set will be a compact convex polytope of distributions on allowed records. It is the same for both players. By minimax and symmetry there is a law $P$ against which every feasible law scores at most half. Write $p(v)$ for the score against $P$ and $c(v)$ for conflict probability against $P$.

We use the following conditions on this game:

**(i)** Every feasible distribution has changed-row marginals at most $\delta$. The baseline minimum record with no extras is feasible. The uniform one-row deviation is feasible on a set of at least $1/\delta$ free rows outside that minimum's private path: plant its decoded value, play the new minimum's private transcript and include the planted row.

**(ii)** For the actual future union $Y$ of changed rows after this stage, every otherwise qualifying record $e$ with $D(e)\subseteq Y$ is allowed and has $p(e)\le1/2$. The row sets

$$
H=\{x:\Pr_{r,h\sim P}[x\in W(r,h)]\ge\delta\},\quad
H_v=\{x:\Pr_{r\sim P}[x\in W(v,r)]\ge\delta\}
$$

are frozen to baseline except for the chosen record's patch $D(v)$. Draws in the first probability are independent. In particular $Y$ misses these sets, and $|Y|\le TU$.

**Lemma 2.** Under (i) a distinguished record $v$ can be drawn by conditioning $P$ on an event of mass at least $.01$. Under (ii), for every such $v$, set $F=B+D(v)+Y$. If the least key $w$ of $F$ misses $D(v)$ privately, then with probability at least $.004$ over a fresh $r\sim P$, the comparison of $w,r$ on $F+D(r)$ with their supplied transcripts is valid and reads a row in $D(v)$.

**Proof.** By the strong-record lemma of [2], $S=\{p>.58,\ c\le.001\}$ has mass at least $.04$. Its proof uses only (i) and minimax: the two deviations bound each key mass by $.51$, and three independent records have all comparisons preserved on their common patched table except with probability at most $9U\delta$. The resulting second moment exceeds $.31$. Against $P$ conditioned on $S$, at least a third of that conditional mass scores at least $1/4$. Use this latter set as the conditioning event.

Write $b(r)=\Pr_h[Y\cap W(r,h)\ne\varnothing]$. Both $b(v)$ and $\mathbb E b(r)$ are at most $TU\delta$. Retain $r\in S$ compatible with $v$ with $v\preceq r$, requiring that $Y$ miss $W(v,r)$, that $b(r)\le.01$, and that $D(r)$ miss the private path of $w$ and the joint path of $w,v$ on $F$. Their mass is at least $.04/4-.001-101TU\delta-(t+s)\delta>.008$. On $F+D(r)$, both private transcripts replay and $w\preceq v\preceq r$.

If the claim fails, more than $.004$ mass also misses $D(v)$ on the joint path of $w,r$. Choose $q$ of these records with disjoint changed sets; previous choices exclude at most $qU\delta$ mass. Pool all the $Y$-assignments seen on the $q$ paths into the private record of $w$. This needs at most $qs$ extras. The resulting record $e$ has $E=D(e)\subseteq Y$, so (ii) yields $p(e)\le1/2$. For each selected $r$, the comparison $w\preceq r$ still holds on $B+E+D(r)$ by replay.

For independent $h\sim P$, discard conflicts with $r$, intersections of $Y$ with $W(r,h)$, and changes by $h$ on the private path of $w$ or the preserved joint path of $w,r$. This costs at most $.011+(t+s)\delta$. Otherwise $e,h$ are compatible and transitivity on $B+E+D(r)+D(h)$ transfers the score of $r$ against $h$ to $w$ as a lower bound. Removing $D(r)$ can spoil that transfer only if the joint path of $e,h$ on $B+E+D(h)$ meets $D(r)$. That path is common to all $q$ choices and hits at most $s$ disjoint patches. Thus $p(e)>.58-.011-(t+s)\delta-s/q>1/2$, a contradiction. $\square$

## 3. Maintaining all subset constraints

At each stage impose, for every nonempty set $A$ of free addresses, the constraint

$$
\Pr_{v\sim P}[A\subseteq D(v)]\le\delta^{|A|}.
$$

In addition to these constraints on distributions we restrict individual records, as described below. The empty patch is always allowed. For the equilibrium $P_j$ at stage $j$ define, with $k=1/\delta$,

$$
\Phi_j(S)=\mathbb E_{r\sim P_j}(1+k)^{|S\cap D(r)|}.
$$

It starts at one. The cost of adding $x\notin S$ is

$$
c_j(S,x)=k\,\mathbb E_{r\sim P_j}\left[\mathbf 1_{x\in D(r)}(1+k)^{|S\cap D(r)|}\right].
$$

The cost increases weakly with $S$. Call $S$ good for $j$ if it admits an insertion order with every cost at most $1/(2L)$. This property is hereditary by deleting elements of the order. Equivalently every nonempty subset has a possible last element of cost at most $1/(2L)$, computed on that subset minus the element. Therefore a good set of size at most $L$ has potential at most $3/2$.

At stage $i$ write $S_j$ for the union of the chosen patches strictly between $j$ and $i$. Allow a record $v$ only when $S_j\cup D(v)$ is good for each $j<i$. Inductively all current $S_j$ are good. This is a restriction on the finite support before choosing the equilibrium, not a condition involving future play.

For each earlier game,

$$
\sum_{x\notin S_j}c_j(S_j,x)\le kU\Phi_j(S_j)\le 3U/(2\delta).
$$

Indeed each term inside the expectation is counted at most $U$ times. At most $3LU/\delta$ addresses fail its insertion test. All earlier games together exclude at most $3L^2/\delta=3N/128$ addresses. The heavy sets frozen at earlier stages cost at most $6TU/\delta=o(N)$ more. After omitting the baseline winner's path, more than $1/\delta$ choices remain. Uniform planting on these addresses satisfies every subset constraint since the change set is a singleton. This proves (i) at every stage.

Write $Y_i$ for the union of all later chosen patches. It is good for $i$ by induction. If a qualifying stage-$i$ record has $D(e)\subseteq Y_i$, then $S_j\cup D(e)\subseteq Y_j$ for each $j<i$, so it was allowed. For every nonempty $A\subseteq D(e)$,

$$
1+k^{|A|}\Pr_{r\sim P_i}[A\subseteq D(r)]\le\Phi_i(Y_i)\le 3/2.
$$

All constraints affected by mixing in $e$ thus have strict slack. Since there are finitely many, a positive mixture is feasible and minimax gives $p(e)\le1/2$. This proves (ii). Finally the conditioning in Lemma 2 gives, before the distinguished draw at stage $j$,

$$
\Pr[A\subseteq D(v_j)\mid\text{past}]\le100\delta^{|A|}\qquad(A\ne\varnothing).
$$

The inequality also holds for sets meeting already fixed rows, when the probability is zero.

## 4. Recording individual discoveries

Choose equilibria by a fixed rule. Draw $r_i\sim P_i$ before the distinguished draw at stage $i$, independently of it given the prior restrictions. Never use these voters to select any restrictions. Let $B_i$ be the baseline at that stage and update it by $D(v_i)$. Complete by the final baseline $F$. Conditional on all distinguished draws the voters retain their respective laws. Run the $T$ experiments in Lemma 2 on $F+D(r_i)$, extending joint algorithms on inconsistent inputs arbitrarily within budget.

Call an address in $D(v_j)$ discovered if queried in some comparison $i\le j$, even when the voter masks its value. Let $H_\ell$ count distinct addresses discovered through batch $\ell$. At most $t$ of the disjoint patches are read privately by the final winner. Counting only discoveries of stage $i$ by comparison $i$ gives

$$
.004(T-t)\le\mathbb E H_R,\qquad H_R\le TU.
$$

We can assume $R\le n$, as the theorem is immediate otherwise. Use $a=K+3n(t+1)$ bits for the final key and private transcript. For each address discovered through the preceding batch use

$$
b=n+1+\lceil\log(Ts+1)\rceil
$$

bits: the final value and one occurrence among the $Ts$ probe slots, reserving zero for padding. Choose the smallest comparison index among previous occurrences discovering this address and the first occurrence there. The ordinal is within the comparison across batches. No address or stage number is needed.

Fix a candidate advice string. For each target $j$, simulate comparisons $i\le j$ in increasing index order, using $B_i$ and the given voter. Simulate the old batches and list the addresses of the new batch without answering it. At any advised old occurrence, store the advised final value in a dictionary indexed by the simulated address, before applying the voter override. Old queries use the dictionary where available and otherwise $B_i$, in either case with $D(r_i)$ overriding. The dictionary persists across comparisons. Invalid advice may be interpreted arbitrarily within the query limits. The resulting list of at most $Ts$ addresses, including the old batches, is predictable before $v_j$ is drawn.

For correct advice this simulation is exact. On any old query, a change from before $i$ is already reflected in $B_i$. A change at or after $i$ is a discovery whose advised occurrence has already been reached or is the current query. A stored value is always the final value even when the original query used a voter override. Thus all old answers and all next addresses agree by induction. The use of the smallest comparison index, not the globally earliest batch, is what makes prediction from a prefix of the stage history possible.

For fixed advice, prescribe $h$ pairs consisting of a target stage and a position in its list, with addresses required to be distinct within each stage. Immediately before each indicated draw, discard repeated or missing positions and addresses by declaring such a prescription unsuccessful. The conditional probability of all $m$ hits at that stage is at most $100\delta^m$. Iterating in increasing stage order and summing over at most $(T^2s)^h$ prescriptions gives a bound on the probability of predicting $h$ distinct changed addresses:

$$
(100T^2s\delta)^h=2^{-\gamma h},\qquad \gamma=n-\log(12800T^4sU^2).
$$

This bound holds for each fixed advice string before conditioning on any of its predictions.

Put $C_0=0$ and $C_\ell=\lceil(a+bC_{\ell-1}+n)/\gamma\rceil$. At the first failed cap $H_\ell>C_\ell$, some advice of length $a+bC_{\ell-1}$ predicts at least $C_\ell$ hits, including earlier ones. The union bound over strings and batches gives failure probability at most $R2^{-n}$. Here $\gamma=(.6-o(1))n$ and $b=(1.1+o(1))n$, so $b/\gamma<2$ eventually. Consequently

$$
.004(T-t)\le C_R+TU R2^{-n}\le O((1+a/n)2^R)+o(1).
$$

This proves Theorem 1. If only batch width is bounded by a polynomial then $R\le n$ still implies polynomial total cost. More generally $T=2^{\lfloor\alpha n\rfloor}$ with fixed $0<\alpha<1/4$ gives asymptotic ratio $(1+\alpha)/(1-4\alpha)$. For polynomial key length, $\liminf R/n$ is at least $\alpha/\log_2((1+\alpha)/(1-4\alpha))$ for every such fixed $\alpha$, hence at least $(\ln 2)/5$ by letting $\alpha\downarrow0$.

## 5. Finite results in Lean

For finite weighted patches, `../Spread.lean` proves the deletion, insertion and potential bounds in `Game.hereditary`, `Game.extend` and `Game.potential`. `Game.total_cost` bounds the sum of insertion costs on a candidate set. `Game.slack` gives simultaneous strict slack for nonempty subsets when the potential is below two.

In `../LinearDepth.lean`, `Process.multi_prescribed` and `Process.multi_tail` bound simultaneous hits for a finite family of prescriptions with a specified total number of distinct requests, allowing several requests per stage. Indexing the family by advice, stage and slot choices uses $p=100\delta$, since $100\delta^m\le p^m$ for $m\ge1$.

## References
1. O. Korten and T. Pitassi, [*Strong vs. Weak Range Avoidance and the Linear Ordering Principle*](https://eccc.weizmann.ac.il/report/2024/076/), ECCC TR24-076, 2024.

2. *Constant-round range avoidance comparisons with polynomial probes require $2^{n/2}/\operatorname{poly}(n)$ key bits*, companion manuscript, Sections 2–4.

3. O. Korten, [*Tight Depth Lower Bounds for Stretch Amplification*](https://eccc.weizmann.ac.il/report/2026/302/), ECCC TR26-302, 2026.

4. *Range avoidance by separate comparisons requires $\Omega(N^{1/3})$ queries by the winner*, companion manuscript.
