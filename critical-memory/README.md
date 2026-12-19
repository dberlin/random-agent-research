# Square-root memory is optimal for causal smoothing at the entropy threshold

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](CriticalMemory.lean)

## Abstract

A causal encoder needs just $\Theta(\sqrt n)$ bits of memory to match, up to constant factors, the best relative entropy attainable with the entire input history. Before seeing each biased bit the encoder decides whether to complement it. An independent channel reveals each transmitted bit with probability equal to the source entropy in bits. Sending the input unchanged gives relative entropy linear in $n$ against the erased fair source. We prove that the minimum over deterministic $W$-state encoders is of order $\sqrt n+n/(1+\log W)$, uniformly in $W$. If $B=\log W$ tends to infinity and $B^2=o(n)$, the minimum is asymptotic to $n\sigma^2/(2B)$, where $\sigma^2$ is the one-step information variance. The encoder never observes the erasures.

## 1. A causal permutation with limited memory
Let $X_i$ be independent with $w_0=a$, $w_1=1-a$, where $0<a<1$ and $a\ne1/2$. At time $i$ a machine in state $s$ emits $X_i\oplus f_i(s)$ and moves to $g_i(s,X_i)$. The initial state is fixed. The deterministic tables may depend on the length and time. Only the current state, not the clock or the description of the tables, counts toward the width $W$. Independently, $R_i$ is Bernoulli with parameter $r\in(0,1)$; the observer sees the emitted bit if $R_i=1$ and an erasure otherwise. The machine sees none of the $R_i$.

Let $P$ be the observation law and $Q$ its analogue for independent fair bits. Write $D_{n,W}$ for the minimum of $D(P\Vert Q)$ over these machines. There are finitely many relevant tables, and changing the initial state just renames states. All logarithms are natural. Put

$$
 Z_i=\log w_{X_i}+R_i\log 2,\qquad B=\log W.
$$

At the entropy threshold $r\log 2=-\sum_x w_x\log w_x$, these increments have mean zero and variance

$$
 \sigma^2= a(1-a)\log^2\!\frac{a}{1-a}+r(1-r)\log^2 2>0.
$$

The identity machine has divergence $nr(\log 2+\sum_x w_x\log w_x)$. The problem is how much of this loss can be eliminated by remembering past bits.

**Theorem 1 (Memory law).**
At the entropy threshold, uniformly in $W\ge1$ as $n\to\infty$,

$$
 D_{n,W}=\Theta_a\!\left(\sqrt n+\frac{n}{1+B}\right).
$$

For every sequence with $B\to\infty$ and $B^2/n\to0$,

$$
 \lim_{n\to\infty}\frac{B}{n}D_{n,W}=\frac{\sigma^2}{2}.
$$

In particular, even the complete input prefix cannot reduce the order below $\sqrt n$: it can be stored using $2^n$ states. Conversely $O(\sqrt n)$ bits suffice, and $o(\sqrt n)$ bits do not. For $W=\lceil n^k\rceil$ with fixed $k>0$ the answer is asymptotic to $\sigma^2 n/(2k\log n)$.

Classical second-order resolvability bounds concern the size of a random seed for a block encoder [[1]](https://arxiv.org/abs/1404.5507). Sequential channel synthesis [[2]](https://arxiv.org/abs/2202.03100) studies a sequential encoder and decoder. Here the source probabilities are prescribed, the map is a causal permutation, and the resource is the number of possible internal states. The bounded walk below is related to upward truncated variation [[3]](https://arxiv.org/abs/0912.4533); its initial condition lets the first run start without a charge.

## 2. A common comparison process
For $h\ge0$ start at $C_0=0$ and put

$$
 C_i=\min\{h,(C_{i-1}-Z_i)_+\},\quad U_i=(Z_i-C_{i-1})_+,\quad
 V_i=(C_{i-1}-Z_i-h)_+,\quad F_h=\sum_{i=1}^n U_i.
$$

The walk is used to analyze the machine, not to implement it. In particular its dependence on $R_i$ does not give the encoder feedback.

**Theorem 2 (Finite comparison).**
For every $r$, every $u\ge0$ and every length,

$$
 D_{n,W}\ge {\mathbb E}F_{B+2u}-u-2ne^{-u}.
$$

For any $h\ge0$ satisfying $h+2u\le B$,

$$
 D_{n,W}\le {\mathbb E}F_h+u+ne^{-u}.
$$

### Converse by a mixture of suffix laws
Let $M_i^s$ denote the likelihood of observations $i+1,\ldots,n$ from state $s$ at time $i$, relative to the fair suffix. Thus $M_n^s=1$. On the true trajectory write $L_i=\log M_i^{s_i}$. Keeping just the true next edge gives $L_i\ge Z_{i+1}+L_{i+1}$. With $h=B+2u$ and $\delta=e^{-u}$ define, backwards on the observed suffixes,

$$
 A_n=\delta,\qquad A_i=e^{-\delta}\left(A_{i+1}+e^{-h}\sum_s M_{i+1}^s\right).
$$

Each suffix likelihood has reference mean one, so $\mathbb E_Q A_i\le\delta$ by $We^{-h}=\delta^2$ and $1+\delta\le e^\delta$. Conditional on the past input and past observations the actual suffix has density $M_i^{s_i}$. Hence $\mathbb E[A_i e^{-L_i}]\le\delta$ without any independence assumption on the hidden state and its past.

Put $P_i=\max\{L_i-C_i,\min(L_i,\log A_i)\}$. One has

$$
 U_{i+1}+P_{i+1}\le P_i+\delta+A_i e^{-L_i}.
$$

Indeed, on a lower overshoot $P_{i+1}\le L_{i+1}$ suffices. Otherwise the term $L_{i+1}-C_{i+1}$ is at most $L_i-C_i$ unless the upper boundary clips the step. In the latter case it is at most $\log A_i+\delta$, as is $\log A_{i+1}$ in every case. Finally $\log A_i\le P_i+A_i e^{-L_i}$ by $\log x\le x$. Summation gives the lower bound since $P_0=L_0$ and $P_n\ge-u$.

### Selection of a deterministic machine
Choose independent fair flips at each time and state, and independent uniform destinations for each time, state and input bit. Fix the actual inputs and reveal mask. For a suffix of length $k$ starting in true state $s$, evaluate the candidate likelihood from state $t$ at the actual output, then average over the tables. Call the result $L(s,t)$. If $F_h(c)$ is the suffix gain starting at $c\in[0,h]$, set $A=\exp(F_h(c)+k\delta)$. We claim

$$
 L(s,s)\le e^{c+u}A,\qquad W^{-1}\sum_t L(s,t)\le A.
$$

Both hold at length zero. Put $c'=\min(h,(c-Z)_+)$ and $g=(Z-c)_+$ for the first step. Write $A'=\exp(F_h(c')+(k-1)\delta)$ for the remaining suffix. For $t\ne s$ the independent flips give expected likelihood multiplier one, and the candidate destination is uniform independently of the actual destination. For $t=s$ the opposite edge contributes at most $A'$ and the true edge at most $e^{Z+c'+u}A'$. Since $Z+c'\le c+g$, the bounds before the last factor $e^\delta$ are at most $e^g A'$ times $1+e^{c+u}$ on the diagonal and $1+e^{c+u}/W$ on average. Now $e^{-c-u}\le\delta$ and $e^{c+u}/W\le\delta$. This proves the induction. Taking $c=0$ and applying Jensen's inequality to the logarithm proves the upper bound on average, hence for some deterministic machine.

## 3. The size of the gain
Let $K=\max|Z_i|$ over the four possible letters. Centering and the update give $\mathbb E C_n+\mathbb E\sum V_i=\mathbb E F_h$. Applying $2hc-c^2$ to the update gives the exact balance

$$
 2h\mathbb E F_h+\mathbb E\sum_i(U_i^2+V_i^2)=n\sigma^2+\mathbb E(2hC_n-C_n^2).
$$

Both overshoots are at most $K$, and the final potential lies between zero and $h^2$. Thus for $h>0$,

$$
 \frac{n\sigma^2}{2(h+K)}\le\mathbb E F_h\le\frac{n\sigma^2}{2h}+\frac h2.
$$

There is also a lower bound $c_0\sqrt n$ independent of $h$. Indeed $F_h\ge (\sum Z_i)_+$ and the centered sum $S$ satisfies $\mathbb E S^2=n\sigma^2$ and $\mathbb E S^4\le D n^2$ with $D=\mathbb E Z_1^4+3\sigma^4$. Use $b^2=(D+1)/\sigma^2$ in $(b\sqrt n)^2 S^2\le(b\sqrt n)^3 |S|+S^4$ and $\mathbb E|S|=2\mathbb E S_+$.

**Proof of Theorem 1.**
Put $t=\min(1+B,\sqrt n)$. For $t\ge2$ use $h=t/4$, $u=t/8$ in the upper bound; $e^{-u}\le1/u$ gives $O(n/t)$. For $t<2$ use the identity encoder. For the lower bound take $u=2\log(kt)$ with a fixed large $k>1$. When $t=1+B$ the denominator $B+2u+K$ is at most $(7+K)kt$. When $t=\sqrt n$ use the width-independent bound. In either case the gain is at least $c n/(kt)$ for $c=\min(c_0,\sigma^2/(2(7+K)))$. The error $2n/(kt)^2$ is at most one quarter of this for $k\ge8/c$, and $2\log(k\sqrt n)=o(\sqrt n)$ absorbs the other error uniformly. As $n/t$ is the maximum of the two scales, this proves the order statement.

Finally take $u=2\log B$ and $h=B-2u$ for the upper bound. Both capacities $B\pm2u$ are asymptotic to $B$. Multiplication by $B/n$ makes the additive errors vanish when $B^2/n\to0$, giving the asserted limit.

## 4. The crossover at square-root memory
A discrete cosine calculation gives the whole transition, not just its order. It avoids passing a pathwise reflection map through a functional limit theorem.

**Theorem 3 (Crossover).**
At the entropy threshold, if $B/\sqrt n\to c\in(0,\infty)$, then

$$
 \frac{D_{n,W}}{\sqrt n}\longrightarrow
 \frac{\sigma^2}{2c}+
 \frac{2c}{\pi^2}\sum_{k=1}^{\infty}
 \frac{1-\exp(-\sigma^2\pi^2 k^2/(2c^2))}{k^2}.
$$

**Proof.**
Consider any capacities $h=h_n$ with $h/\sqrt n\to c$. The overshoot estimates above imply

$$
 \mathbb E\sum_{i=1}^n(U_i^2+V_i^2)
 \le K(n\sigma^2/h+h)=O(\sqrt n).
$$

For a fixed integer $k\ge1$ set $f(x)=\cos(k\pi x/h)$ and $\lambda=\sigma^2 k^2\pi^2/2$. Conditional on $C_{i-1}=x$, Taylor expansion before clipping gives

$$
 \mathbb E f(x-Z_i)=(1-\lambda/h^2)f(x)+O_k(h^{-3}).
$$

The derivative vanishes at both ends. Clipping therefore changes this estimate by at most $(k\pi)^2\mathbb E[U_i^2+V_i^2\mid C_{i-1}=x]/(2h^2)$. For all sufficiently large $n$ the multiplier lies in $[0,1]$. Iteration from $f(0)=1$ now gives

$$
 \mathbb E f(C_n)=(1-\lambda/h^2)^n+
 O_k\left(n/h^3+h^{-2}\mathbb E\sum_i(U_i^2+V_i^2)\right)
 \longrightarrow e^{-\lambda/c^2}.
$$

For $0\le y\le1$ the absolutely convergent cosine expansion of the quadratic potential is

$$
 2y-y^2=\frac4{\pi^2}\sum_{k=1}^\infty\frac{1-\cos(k\pi y)}{k^2}.
$$

It follows by subtracting the Fourier series of the second Bernoulli polynomial at $y/2$ from its value at zero. Substitute $y=C_n/h$, take expectations term by term and use the bound $2/k^2$ to pass to the limit. The quadratic balance gives the displayed expression for $\mathbb E F_h/\sqrt n$. In Theorem 2 take $u=\log n$. Both capacities have the same normalized limit, and both errors are $o(\sqrt n)$.

## References

1. S. Watanabe and M. Hayashi. [Strong Converse and Second-Order Asymptotics of Channel Resolvability](https://arxiv.org/abs/1404.5507). 2014.
2. L. Yu and V. Anantharam. [Sequential Channel Synthesis](https://arxiv.org/abs/2202.03100). 2022.
3. R. M. Łochowski. [Truncated variation, upward truncated variation and downward truncated variation of Brownian motion with drift](https://arxiv.org/abs/0912.4533). 2011.

## Lean proof

Run `lake exe cache get` and `lake build`. The project uses Lean 4.36.0 and a pinned Mathlib revision. `tectonic main.tex` produces `main.pdf`.

[Source](Source.lean) defines the observation likelihood and machine. [Converse](Converse.lean) bounds every machine by a discounted mixture of suffix densities. [Direct](Direct.lean) selects a deterministic machine. [Buffer](Buffer.lean), [Moments](Moments.lean) and [Rates](Rates.lean) give the finite and asymptotic bounds used in [CriticalMemory](CriticalMemory.lean): `comparison`, `memory_law` and `leading_constant`. The formal scale is the maximum of the two terms in Theorem 1, equivalent to their sum up to a factor of two.

[Crossover](Crossover.lean) proves Theorem 3 by a discrete cosine expansion. [Waves](Waves.lean), [CosStep](CosStep.lean), [Evolution](Evolution.lean), [PowerLimit](PowerLimit.lean), [Spectrum](Spectrum.lean) and [SpectralRate](SpectralRate.lean) contain the mode estimates, summation and limit arguments.
