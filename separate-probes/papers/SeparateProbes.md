# Range avoidance by separate comparisons requires $\Omega(N^{1/3})$ queries by the winner

## Abstract

Consider a finite set of keys ordered by deterministic comparisons. Each key queries an $N$-row table before learning its rival's identity. Only the two keys and their private transcripts determine their comparison. If the order is strict and linear on every table and the least key must decode a missing value, that key must read $\Omega(N^{1/3})$ distinct rows in the worst case. There is no bound on the number of keys or the cost of losing keys.

Korten and Pitassi reduce ordinary range avoidance to the linear ordering principle using a comparison that locates the divergence of two paths in $O(\log D)$ predecessor steps for a depth-$D$ forest. We show why the information used in a comparison cannot always be gathered separately. If the winner reads at most $t$ free rows throughout a subcube, fixing at most $100t(t+1)(t+2)/3+t(t+1)$ more rows makes both the winner and its output constant. A finite game on disjoint changes gives this restriction without assuming that the output is correct.

## 1. Introduction

Korten and Pitassi [1, Theorem 1] reduce ordinary range avoidance to the linear ordering principle. For stretch from $n$ to $2n$ bits their forest has depth $D=2^{n+1}-1$. To compare nodes they locate a least common ancestor by binary search, using $O(\log D)=O(n)$ predecessor steps [1, Lemmas 11–12]. These are steps on the constructed forest, not single queries to the original table. Both keys determine the search. Could larger keys gather all the necessary information independently? We allow any finite number of keys and unlimited local computation. The restriction theorem below applies to arbitrary finite domains and alphabets, without an assumption on stretch.

The general ordering principle permits an answer exhibiting a violation of the order axioms. Here every table must give a strict linear order, so a solution is always a least key. Fleming, Gál, Imrek and Marciot [2] study the reverse direction, from the ordering principle to strong avoidance.

**Model.** Let $X,Y$ be nonempty finite sets. A table is a function $f:X\to Y$. For each key in a fixed nonempty finite set, a deterministic procedure reads rows of $f$ adaptively, without knowing the other key. The two keys and their transcripts determine their comparison. Each table gives a strict linear order. The winning key is the least key, and its own transcript determines an output in $Y$; include any separate decoding queries in that transcript. Count distinct rows. Only the query count of the actual winner on each input is bounded. In particular, other keys need not be cheap on that input.

A restriction fixes some rows and leaves the remaining rows independently arbitrary. Put

$$
B(t)=\sum_{r=1}^t \big(100r(r+1)+2r\big)=\frac{100t(t+1)(t+2)}{3}+t(t+1).
$$

**Theorem 1.** Inside any restriction on which the winner reads at most $t$ free rows on every completion, one can fix at most $B(t)$ further rows so that the winning key and its output are both constant on all remaining completions.

**Corollary 2.** If the output avoids the image of every table, $|X|\le B(t)$. In particular, for $n$-bit addresses and $(n+1)$-bit values, $t=\Omega(2^{n/3})$.

**Proof.** Otherwise a free row could be set to the constant output. This is also the obstruction when $t=0$ and just one row is free. $\square$

The theorem asserts existence of one small restriction in each subcube, not a small certificate through every table. For example, put keys that individually see a marked row first, breaking ties by their addresses. One marked row at the first address fixes the winner; certifying the absence of any mark can require all rows.

## 2. A game on disjoint changes

Each record $v$ of a finite nonempty family has two sets of rows $\varnothing\ne D_v\subseteq Q_v$, with $|Q_v|\le r$. Call $v,w$ clean if $Q_v\cap D_w=Q_w\cap D_v=\varnothing$. Each clean pair has a strict winner, and the orientations on every pairwise clean triple are transitive. No condition is imposed on unclean pairs. In particular a record is not clean with itself.

**Lemma 3.** There are a record $v$ and a set $H$ of at most $100(r+1)r$ rows such that every clean winner $w$ against $v$ satisfies $D_w\cap H\ne\varnothing$.

**Proof.** Put $L=100(r+1)$. If the assertion fails, for each $v$ select $L$ clean winners against it, requiring each new change set to avoid the union of the preceding ones. That union has size at most $Lr$. Thus each $v$ has a reply consisting of an entire pack, where a pack is a set of $L$ records with pairwise disjoint change sets.

In a game on packs, each side draws a uniform record from its chosen pack, independently. The payoff $W(x,y)$ is one when $x,y$ are clean and $x$ beats $y$, and zero otherwise. In particular, both directions score zero on a conflict. A pack against itself has expected payoff at most $1/2$, since $W(x,y)+W(y,x)\le 1$. By finite minimax [3], there is a distribution on packs against which every pack scores at most $1/2$. Write $P$ for the resulting distribution on individual records and $p(x)=\mathbb E_{y\sim P}W(x,y)$. Thus $\mathbb E_P p\le 1/2$.

For any fixed $x$, at most $r$ records in a pack have a change meeting $Q_x$. The same probability bound $r/L$ holds for mixtures. Two independent samples from possibly different mixtures are therefore unclean with probability at most $2r/L$.

For each $v$, draw $w$ from its reply pack and $z$ independently from $P$. When $v$ scores against $z$ and $w,z$ are clean, transitivity gives $W(w,z)=1$. Hence

$$
p(v)\le \mathbb E W(w,z)+2r/L\le 1/2+2r/L\le 0.52.
$$

On the other hand three independent records $x,y,z$ from $P$ are pairwise clean except with probability at most $6r/L$. On a clean triple exactly one record beats both others. Thus, summing the three cyclic products $W(x,y)W(x,z)$ and conditioning on the first argument of each product, we have

$$
0.94\le 1-6r/L\le 3\mathbb E_P p^2\le 3(0.52)\mathbb E_P p\le 0.78.
$$

This contradiction proves the lemma. $\square$

## 3. Restricting a winner

Fix a baseline completion $b$. Let $m$ be its winning key and $Q_m$ the free rows read by that key there. Consider all completions agreeing with $b$ on $Q_m$ but with winner different from $m$. Each such completion supplies a record $v$: its winning key, the winning transcript, the set $Q_v$ of free rows read and the subset $D_v$ where the answers differ from $b$. Distinct completions may supply identical transcripts.

Every record beats the baseline transcript of $m$. If $D_v$ were empty the same comparison would hold on $b$, a contradiction. Clean records agree on every common row. They cannot represent the same key, since two compatible runs of one deterministic procedure have identical transcripts, whereas a nonempty change would violate cleanliness. Pairwise clean records are jointly realizable: use their recorded values and fill the remaining rows from $b$. The orientation of each clean pair is independent of this completion, so the hypothesis about triples follows from the linear order.

**Proof of Theorem 1.** Induct on the remaining free query bound $r$, initially $t$. If there are no records, fixing $Q_m$ to baseline fixes the winner and the output. This includes $r=0$. Otherwise take $v,H$ from Lemma 3 and fix all free rows of

$$
Q_m\cup Q_v\cup H
$$

to baseline except that the values on $Q_v$ are those of $v$. The prescriptions agree on overlaps with $Q_m$. This costs at most $2r+100(r+1)r$ rows.

Every later winner reads at least one of these newly fixed rows. Indeed, $v$ still beats $m$, so that winner supplies an old record $w$. If it reads none of the newly fixed rows, then $Q_w$ misses both $Q_v$ and $H$. In particular it forms a clean pair with $v$, represents a different key, and beats $v$ because it wins on this completion. Yet $D_w$ misses $H$, contrary to Lemma 3. The new free bound is therefore at most $r-1$. Applying induction gives the stated sum. $\square$

The argument also works if $w$ is only assumed to miss $D_v$: the remaining fixed rows are at baseline and cannot belong to $D_w$.

## 4. Sparse inputs, advice and circuit inspections

### Sparse witnesses

Fix any original table $b_0$. Suppose $|X|>B(t)$. Correctness, strict order and the winning probe bound cannot all hold even on every table differing from $b_0$ in at most

$$
\binom{t+1}{2}+3
$$

rows. To see this, form records only from promised completions. Maintain a baseline with at most $\binom{t+1}{2}-\binom{r+1}{2}$ changes by leaving every still-free row at its original value. Each step adds at most $r$ changes. Any simultaneous realization for a clean triple needs at most $3r$ further changes, and $3r-\binom{r+1}{2}\le 3$. Thus all comparisons used in the proof are justified on the promise. At termination a single further change plants the constant output. In the binary case $k$ exceptional rows cost $O(kn)$ additional Boolean gates over a baseline circuit by sharing the address tests. Here the table is accessed by circuit evaluation.

### Common advice

Suppose all keys see the same one of $K$ messages, chosen arbitrarily from the table. For this paragraph require at most $t$ queries for every key and message. Only the selected message must produce a strict order with correct answer. Then

$$
|X|\le K\max\{3t,B(t)+1\}.
$$

Process messages successively, never undoing a restriction. If a message fails the strict order axioms on some completion, preserve the private transcripts of at most three witnessing keys. Otherwise Theorem 1 applies to that message, without a correctness assumption. Fix its winner and plant the decoded output at one additional free row. In either case the message is unusable on every remaining completion. If the displayed bound failed we could eliminate every message. This reasoning does not assume a monochromatic subcube of the advice function.

Conversely, for $|Y|>|X|=N$ and $0\le t\le N$, partition $N+1$ distinct outputs into groups of size at most $t+1$. A message names a group containing an absent value. Keys certify an initial segment of present entries by giving one preimage per entry, with length at most the group size minus one. Put valid keys first, longest segment first, using a fixed final tie break; the empty segment is valid. The next entry of a winning certificate is absent. Thus $\lceil(N+1)/(t+1)\rceil$ messages suffice, and for $t=0$ the exact number is $N+1$.

### Shallow inspections of a canonical description

Reserve $k$ distinct payload addresses and $ka$ separate echo addresses among the $2^n$ rows. The variable description consists of words $z_{ij}$ of length $n+1$ for $1\le i\le k$, $1\le j\le a$. Payload $i$ is the bitwise exclusive-or of its $a$ words; echo $(i,j)$ is $z_{ij}$. All remaining rows are zero. Echoes make the description injective, and fixed circuit topology suffices with $O(kan)$ gates.

Allow each key up to $t$ adaptive row queries and $h$ adaptive yes/no tests on the whole description, interleaved arbitrarily. Each possible test is an unbounded fan-in AND/OR circuit with literal inputs, of fixed depth $d$ and size at most $S$. Let $D$ bound the total number of distinct possible tests across all keys and histories. For $M$ keys one can use $D=M(2^{n+1}+2)^{t+h+1}$. Take

$$
\ell=\lceil\ln(4\max\{1,D\})\rceil,\qquad a=\lceil p^{-1}\ln(4k(n+1))\rceil,
$$

where $p=c_d/(\log_2(2S))^{d-1}$ is a sufficiently small survival probability in Rossman's Theorem 6.1 [4]. Under independent random restriction of description bits, the chance any test retains decision-tree depth at least $\ell$ is at most $De^{-\ell}\le 1/4$. The chance some payload coordinate has no free share is at most $k(n+1)e^{-pa}\le 1/4$. Fix a successful restriction and leave exactly one free share per coordinate.

Now every assignment of the $k$ payload words is possible. Each description bit and each echo row depends on at most one payload word. Thus each test costs at most $\ell$ payload reads and an ordinary row query costs at most one. An answer missing from the whole table must be missing from its payload. Corollary 2 gives $k\le B(t+h\ell)$. For example, with $\log_2 M,t,h=O(n)$, polynomial $S$ and fixed $d$, one has $\ell=O(n^2)$; $k=n^{10}$ violates this bound for large $n$ while the description still has polynomial length.

## 5. Finite results in Lean

`Model.stabilize` and `Model.avoidance` in `../SeparateProbes.lean` prove Theorem 1 and Corollary 2 for a model with an injective rank on each table, a least key, winning transcripts and outputs. Compatible runs of the same winning key must agree on path and output, and comparisons of two winning transcripts must agree wherever both replay. Deterministic private procedures satisfy these conditions. `budget_closed` proves the formula for $B(t)$ after multiplication by three.

`../FiniteGame.lean` derives finite minimax from Sion's saddle-point theorem in Mathlib. `../PackGame.lean` proves the averaging contradiction, and `../Packing.lean` constructs disjoint packs and verifies the clean-triple hypotheses.

## References
1. O. Korten and T. Pitassi, [*Strong vs. Weak Range Avoidance and the Linear Ordering Principle*](https://eccc.weizmann.ac.il/report/2024/076/), ECCC TR24-076, 2024, Lemmas 11–12.

2. N. Fleming, A. Gál, D. Imrek and C. Marciot, [*Separations above TFNP from Sherali-Adams Lower Bounds*](https://arxiv.org/abs/2602.16810), 2026.

3. M. Sion, [*On general minimax theorems*](https://doi.org/10.2140/pjm.1958.8.171), Pacific Journal of Mathematics 8, 171–176, 1958.

4. B. Rossman, [*Criticality and Decision Tree Size of AC$^0$*](https://www.math.utoronto.ca/rossman/criticality-circuits.pdf), 2017, Theorem 6.1.
