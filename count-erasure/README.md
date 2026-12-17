# Exponential third moments with a running count and bounded moments with full history

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](CountErasure.lean)

## Abstract

Before transmitting each biased bit, an encoder can either keep it or complement it. How much of the past must the encoder remember to make its noisy output resemble fair bits? We measure the third moment of the output likelihood ratio against the fair reference. Keeping only triples of identical input paths gives the lower bound $[(4-3p)(1+3d^2)/4]^n$ at bias $d$ and erasure probability $p$. Throughout the interval

$$
  \frac{4d^2}{1+3d^2}<p\leq\frac{3d}{2+d},
$$

that bound decays. We prove that the moment nevertheless grows exponentially for every encoder that sees the time and the exact number of preceding ones. A deterministic encoder with access to the full prefix attains a bound independent of length. The interval is nonempty for every $0<d<3/5$. Both statements hold unchanged for independent bit flips of probability $e$ when $p=4e(1-e)$.

## 1. A restriction on causal encoders

Take independent input bits with probabilities $a=(1+d)/2$ for zero and $b=(1-d)/2$ for one, where $0<d<1$. An encoder assigns a bit to every proper input prefix. The transmitted bit is the next input bit XOR the assigned bit. Thus a length-$n$ encoder is a depth-$n$ binary tree, with edges indexed by the input rather than the transmitted bit. It sees no channel outcomes. A *count rule* assigns the bit $f(t,k)$ at every prefix of length $t$ and Hamming weight $k$. The table is arbitrary and may depend on $n$.

Independently erase each transmitted bit with probability $p$. Let $P_T$ be the output law of tree $T$ and let $Q$ be the product law with masses $p,(1-p)/2,(1-p)/2$ on $*,0,1$. Write

$$
 M_T(w)=P_T(w)/Q(w),\qquad U(T)=\mathbb E_Q M_T^3.
$$

The order-three Rényi divergence is $\tfrac12\log U(T)$. With no noise, every tree permutes the input words and the moment is independent of the tree. Erasure changes this: prefixes with different hidden bits can contribute to the same output.

**Theorem 1 (Count versus history).**
Suppose $0<d<1$ and

$$
  \frac{4d^2}{1+3d^2}<p\leq\frac{3d}{2+d}.
$$

There are constants $g>1$ and $C<\infty$, depending only on $p,d$, such that at every length $n$:

1. Every count rule has $U(T)\geq g^n$;
2. Some deterministic depth-$n$ tree has $U(T)\leq C$.

The same inequalities hold for a binary symmetric channel of crossover probability $e$ with $4e(1-e)=p$, using the uniform binary reference.

The difference of the two endpoints has numerator $d(1-d)(3-5d)$ over the common denominator $(2+d)(1+3d^2)$. For instance, take $d=1/4$ and $p=1/3$. Expanding the cube and keeping only triples following the same hidden path gives $(57/64)^n$, weaker even than Jensen's bound of one. Indeed, on an erasure a coincident step has total weight $a^3+b^3$, and on a reveal it has weight $4(a^3+b^3)$. The proof below also counts paths that separate. When counts meet, the next flips have to agree even if the prefixes are different.

Rényi resolvability studies how well a random seed and an encoder can approximate a target output law. Yu and Tan [[1]](https://arxiv.org/abs/1707.00810) treat orders through two, and Yu [[2]](https://arxiv.org/abs/2402.07660) treats all orders. Here the input law is fixed, the transformations are causal permutations, and the question concerns the loss from identifying prefixes of equal weight. Hirche [[3]](https://arxiv.org/abs/2508.19951) compares symmetric channels by Rényi information orders. Our channel comparison instead fixes an encoder and matches one output moment exactly.

## 2. Three copies of the count process

For a leaf set $M=1$. At a node with flip $s$ and child likelihoods $X,Y$ evaluated on the suffix, the three possible values are

$$
 M(*w)=aX+bY,\qquad M(sw)=2aX,\qquad M((1-s)w)=2bY.
$$

Let $J_n(t;i,j,k)$ be the reference average of the product of three suffix likelihoods, starting at time $t$ with counts $i,j,k$ and $n$ bits remaining. The three copies use the same table and see the same word. Thus $J_0=1$ and $U(T)=J_n(0;0,0,0)$ for a count rule.

Write $w_0=a,w_1=b$, and $s=(f(t,i),f(t,j),f(t,k))$. For a function $F$ of the three input increments, put

$$
 \begin{aligned}
 E F&=\sum_{x\in\{0,1\}^3} w_{x_1}w_{x_2}w_{x_3} F(x),\\
 R_s F&=4\sum_{x\in\{s,\bar s\}}w_{x_1}w_{x_2}w_{x_3}F(x),\\
 K_s F&=p E F+(1-p)R_s F.
 \end{aligned}
$$

Here $\bar s$ complements all three bits. The recursion for $J_{n+1}$ is $K_s$ applied to $F(x)=J_n(t+1;i+x_1,j+x_2,k+x_3)$. The factor four comes from three likelihood factors of two and the reference mass of one half for a revealed bit.

Set

$$
 h=\frac{3(1-d)}{3+2d},\qquad
 V(i,j,k)=h^{3\max(i,j,k)-i-j-k}.
$$

This potential equals one at a common count and lies in $(0,1]$ everywhere. Let $B(x)$ be its value at the new counts divided by its current value. If $m$ is the indicator that at least one currently maximal count increments, then $B(x)=h^{3m-x_1-x_2-x_3}$. Consequently only ties at the maximum and the three flips matter.

**Lemma 1 (Uniform expansion).**
If $0<p\leq 3d/(2+d)$, there is $g>1$ such that $K_s B\geq g$ at every triple of counts for every count rule.

**Proof.**
Sort the counts as $i\leq j\leq k$. Put $L=3ab(1-h)$. Summing the eight increments gives the following values of $E B-1$:

$$
\begin{array}{c|l}
 j<k & ab(1-h)^2[ah(h+2)+b(2h+1)]/h^2 \
$$2pt]
 i<j=k & -L+a^2b(1-h)^2(1/h+2) \
$$2pt]
 i=j=k & -L(1+ah).
\end{array}
$$

For a reveal, the two complementary increments give three possible gains $R_s B-1$:

$$
 \begin{aligned}
 G_0&=3d^2 &&\text{if all flips agree},\\
 G_1&=(1-d^2)(ah^2+b/h^2)-1 &&\text{if the unique maximum is the minority},\\
 G_2&=(1-d^2)(a/h+bh)-1 &&\text{otherwise}.
 \end{aligned}
$$

A tied maximum cannot have different flips at its two occurrences. Thus $G_1$ only needs the first erasure row, and $G_2$ cannot occur in the last row. A common lower bound on the gain is the minimum of

$$
 (1-p)G_0-pL(1+ah),\quad (1-p)G_1,\quad (1-p)G_2-pL.
$$

To see strict positivity even at the upper endpoint, write $D=3+2d$ and $T=3d/[2(1-d)]$. We have $p/(1-p)\leq T$. Substitution gives

$$
\begin{aligned}
 G_0-TL(1+ah)&=\frac{d^2(27-9d+147d^2+135d^3)}{16D^2},\\
 G_1&=\frac{d^2(198+474d+193d^2-65d^3)}{18D^2},\\
 G_2-TL&=\frac{d^2(13+17d-20d^2)}{24D}.
\end{aligned}
$$

All three are positive for $0<d<1$. Add one to the minimum of the three gain bounds to obtain $g$.

Since $K_s$ has nonnegative coefficients and $J_0\geq V$, induction gives $J_n(t;i,j,k)\geq g^n V(i,j,k)$. Evaluating at the three initial zeros proves the first assertion.

## 3. Choosing a deterministic tree

Choose all node flips independently and uniformly. For each fixed word the likelihood has mean one over trees: averaging the two choices at the root gives $aX+bY$ for every head symbol, and induction handles the suffix. For a fixed suffix, $X$ and $Y$ are independent because the two subtrees use disjoint random choices. This independence is conditional on the suffix, not a claim about two observations of the channel.

Let $A_n$ and $B_n$ be the second and third moments averaged over both the tree and the reference word. Starting at $A_0=B_0=1$, expansion gives

$$
 \begin{aligned}
 A_{n+1}&=c_2 A_n+2pab,& c_2&=(2-p)(a^2+b^2),\\
 B_{n+1}&=c_3 B_n+3pab A_n,& c_3&=(4-3p)(a^3+b^3).
 \end{aligned}
$$

For example, the two mixed terms of the erased cube have conditional expectations $3a^2b\,\mathbb E X^2$ and $3ab^2\,\mathbb E Y^2$; reveals have no mixed terms. The strict lower endpoint for $p$ is precisely $c_3<1$. It implies $c_2<1$ since $2d^2/(1+d^2)<4d^2/(1+3d^2)$. Induction now gives

$$
 A_n\leq C_2=1+\frac{2pab}{1-c_2},\qquad
 B_n\leq C=1+\frac{3pab C_2}{1-c_3}.
$$

At least one tree at each depth has moment no larger than the average. Only the selection argument uses randomness.

## 4. Substitution noise

For a fixed suffix write $x,y$ for the likelihoods when the first bit is revealed as zero or one. The erased likelihood is $(x+y)/2$. A binary symmetric channel with a fair reference replaces the two values by $(1-e)x+ey$ and $ex+(1-e)y$. For $p=4e(1-e)$ the exact identity is

$$
 \frac{((1-e)x+ey)^3+(ex+(1-e)y)^3}{2}
 =p\left(\frac{x+y}{2}\right)^3+(1-p)\frac{x^3+y^3}{2}.
$$

At any position the midpoint identity holds with all other observations fixed: earlier nodes act linearly on child likelihoods. Mixing the two reveals at one position preserves this property at every other position. Induction on the number of coordinates therefore replaces the whole binary symmetric channel by the erasure channel without changing the third moment of any tree. This proves the remaining assertion.

## References

1. Lei Yu and Vincent Y. F. Tan. [Rényi Resolvability and Its Applications to the Wiretap Channel](https://arxiv.org/abs/1707.00810).
2. Lei Yu. [Rényi Resolvability, Noise Stability, and Anti-contractivity](https://arxiv.org/abs/2402.07660).
3. Christoph Hirche. [Rényi Partial Orders for BISO Channels](https://arxiv.org/abs/2508.19951).

## Lean proof

`lake exe cache get` followed by `lake build` checks the paper. [Channel](Channel.lean) defines the reference average, encoders and likelihood. [Drift](Drift.lean) and [Counter](Counter.lean) prove the uniform expansion and lower bound. [History](History.lean) proves the upper bound by deterministic selection. [Substitution](Substitution.lean) proves `flip_eq` for every tree. [CountErasure](CountErasure.lean) proves `separation` at all lengths and `interval` for the parameter range.
