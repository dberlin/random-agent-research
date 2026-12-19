# Prefix bounds for entropy and overlap under a shared erasure mask

[PDF](paper.pdf) · [LaTeX](main.tex) · [Lean](TheoremThree.lean)

## Abstract

We compare the erased output of a causal permutation with erased fair bits. The expected maximum prefix score determines minimum relative entropy to within $\log(n+1)$, and a prefix packing determines maximum overlap to within a factor $4(n+1)$. Both bounds allow arbitrary independent input biases and any reveal mask independent of the input. For identically distributed biased bits revealed independently at the entropy threshold, the minimum relative entropy falls below the expected maximum prefix score by $\gamma\log n+o(\log n)$. The maximum overlap is asymptotic to $\sqrt{2/\pi}\,\gamma(\log n)/(\sigma\sqrt n)$, where $\sigma$ is the standard deviation of a score increment. We identify the common coefficient $\gamma$ through the relative entropy of a mixture of Bessel and Brownian increments.

## 1. The observation shared by two paths
The input consists of independent bits with probabilities $w_i(0),w_i(1)>0$. A causal permutation emits $X_i$ or its complement according to the preceding inputs. A random set $m\subseteq\{1,\ldots,n\}$, independent of the inputs, specifies which positions are revealed. The observer sees $m$ and the revealed bits. The encoder does not see $m$. Write $P_T$ for this observation law and $Q$ for the law of the same mask with independent fair revealed bits. This fixed reference is uniform on $2^{|m|}$ strings given $m$, even when comparing with a noninvertible causal map. The two objectives are

$$
 D_n^*=\min_T D(P_T\Vert Q),\qquad O_n^*=\max_T\{1-\mathrm{TV}(P_T,Q)\}.
$$

The optimizers need not be the same. Relative entropy uses natural logarithms; overlap is the sum of the smaller masses at each observation. In contrast to block resolvability [[1]](https://arxiv.org/abs/1404.5507) the encoder here cannot reorder bits or consume an independent seed.

Set $R_t=|m\cap[1,t]|$, $S_t(x)=\log \mathbb{P}(X_{1:t}=x_{1:t})+R_t\log2$, $S_0=0$. Write $L=\max_{t\le n}S_t$ and let $\tau$ be its first maximizer. For a fresh input under the *same* mask put

$$
 q_t(z)=\mathbb{P}\{\max_{t\le j\le n}(S_j-S_t)\le z\mid m\},\qquad q_t=q_t(0).
$$

For fixed $m$ a packing consists of weights $0\le v_m(x)\le\mathbb{P}(X=x)$ such that for every $t$ and $x$,

$$
 b_t(x)=2^{R_t}\sum_{y_{1:t}=x_{1:t}}v_m(y)\le1.
$$

Let $K_n$ be the expected maximum packing mass, allowing a different packing for each mask.

**Theorem 1 (Finite bounds).**
For every input law and mask law as above,

$$
\begin{aligned}
 \mathbb{E} L-\log(n+1)&\le\mathbb{E}[L+\log q_\tau]\le D_n^*\le\mathbb{E} L+\log(n+1),\\
 K_n/(4(n+1))&\le O_n^*\le K_n.
\end{aligned}
$$
The lower bound on divergence and the upper bound on overlap apply even to arbitrary causal maps.

### Prefixes and relative entropy
Fix $m$ and partition inputs by $(\tau,X_{1:\tau})$. A realized group with prefix $x_{1:t}$ has mass $\mathbb{P}(X_{1:t}=x_{1:t})q_t$: the strict record is fixed by the prefix and the suffix must survive. The group has at most $2^{|m|-R_t}$ distinct observations. Conditional on the group, the mean log observation probability is at least the log of the group mass divided by this number, by the entropy bound for a finite support. Adding $|m|\log2$ gives the middle lower bound. Since $\mathbb{P}(\tau=t\mid m)=p_t q_t$, where $p_t$ is the conditional strict-record probability, $\mathbb{E}[-\log q_\tau]\le H(\tau\mid m)\le\log(n+1)$ after averaging over masks.

For the opposite direction choose an independent fair flip at each input prefix. For a pair $x,y$ with longest common prefix $t<n$, a reveal at $t+1$ precludes collision. Otherwise all subsequent revealed comparisons are fair and independent. For $x=y$ the collision probability is one. Thus in all cases

$$
 2^{|m|}\mathbb{P}_T\{T(x)|_m=T(y)|_m\}\le
 \sum_{t:x_{1:t}=y_{1:t}}2^{R_t}.
$$

Averaging over $y$ bounds the mean likelihood at the true output of $x$ by $\sum_t e^{S_t(x)}\le(n+1)e^{L(x)}$. Jensen's inequality and selection after averaging over masks give a deterministic tree.

### Packing, collision energy and barriers
Clip each observation mass to the smaller of its mass and $2^{-|m|}$, distributing this retained mass among its preimages proportionately. All extensions of a prefix of length $t$ have at most $2^{|m|-R_t}$ observations, so their retained mass is at most $2^{-R_t}$. The weights therefore give a packing of total mass equal to overlap.

Conversely take any subweights $v_m$ dominated by the source, without requiring feasibility. On an observation let $w$ be the induced retained mass. The overlap contribution is at least $w-2^{|m|}w^2$. Expanding the square and using the collision estimate gives

$$
 O_n^*\ge\mathbb{E}_m\left[\sum_x v_m(x)-\sum_x v_m(x)\sum_{t=0}^n b_t(x)\right].
$$

For a feasible packing scaled by $1/(2(n+1))$, the sum of loads is at most $1/2$. This proves Theorem 1. The same argument gives sharper bounds when a suffix test certifies small retained mass.

**Theorem 2 (Barrier comparison).**
For each mask choose an event $E_m$ and, for each $t$, a test $B_{m,t}$ depending only on bits after $t$, with $E_m\subseteq B_{m,t}$. Suppose that on $E_m$,

$$
 \sum_{t=0}^n e^{S_t(x)}\mathbb{P}_X(B_{m,t})\le\eta.
$$

Then for any mask-dependent height $H_m$,

$$
 (1-\eta)\mathbb{P}(E_m)\le O_n^*\le \mathbb{P}(L\le H_m)+\mathbb{E}_m e^{-H_m}.
$$

**Proof.**
Retain exactly the inputs in $E_m$. Independence across the split at $t$ bounds their load by $e^{S_t(x)}\mathbb{P}_X(B_{m,t})$. For the upper bound partition $\{L>H_m\}$ into disjoint cylinders at first passage. A feasible packing on such a cylinder has mass at most $2^{-R_t}$, at most $e^{-H_m}$ times its source mass. Sum and use Theorem 1.

## 2. The critical specialization
Now let $w_i=(a,1-a)$ with $1/2<a<1$ and reveal independently with probability $r=H(a,1-a)/\log2$. The increments of $S$ are centered, bounded and independent. Let $\sigma^2$ be their variance, $\rho=r(1-r)\log^2(2)/\sigma^2\in(0,1)$. The mask accounts for the fraction $\rho$ of the variance. In particular two input paths under the same mask do not have independent score processes.

Write $J$ for a three-dimensional Bessel process from zero, $V$ for an independent Brownian motion and $Y=\sqrt\rho J+\sqrt{1-\rho}\,V$. Let $D_{[s,t]}(Y)$ be relative entropy of its increments on $[s,t]$, relative to standard Brownian increments. Define

$$
 \gamma=\frac12-\lim_{u\to\infty}\frac{D_{[1,e^u]}(Y)}{u}.
$$

The limit exists: the numerator is superadditive by the chain rule, independent reference increments and scaling. The adapted-drift entropy bound [[2]](https://arxiv.org/abs/1006.3028) applied to $dJ_t=dB_t+dt/J_t$ gives an upper bound $\rho u/2$ since $\mathbb{E} J_t^{-2}=1/t$. Testing against the deterministic mean drift $\sqrt{2\rho/(\pi t)}$ gives a lower bound $\rho u/\pi$. Hence

$$
 (1-\rho)/2\le\gamma\le1/2-\rho/\pi.
$$

The conditioning here weights masks by survival probability; it is not the almost-sure persistence exponent for a typical random wall [[3]](https://arxiv.org/abs/1507.08578).

**Theorem 3 (Common survival coefficient).**
At criticality the two optima satisfy

$$
 D_n^*=\mathbb{E} L-\gamma\log n+o(\log n),\qquad
 O_n^*\sim\frac{\sqrt{2/\pi}}{\sigma}\,\gamma\,\frac{\log n}{\sqrt n}.
$$

We first derive bounds that do not require the entropy limit, then identify the coefficient and transfer it to both criteria.

### Bounds without a Brownian approximation
Before identifying the coefficient, one can bound both optima using only finite sums:

$$
 D_n^*=\Theta(\sqrt n),\qquad
 \frac{c}{\sqrt n}\le O_n^*\le\frac{C(1+\log n)}{\sqrt n}\quad(n\ge1).
$$

Here and below positive constants may depend on the fixed source. The lower overlap bound requires a collision estimate, not just a count of paths.

Write $Z_t=-S_t$ and $G_n(h)=\{\min_{0\le t\le n}(h+Z_t)\ge0\}$, and put $u_n(h)=\mathbb{P}(G_n(h))$. For either sign of $Z$, the second and fourth moments of $Z_n$ are $n\sigma^2$ and $O(n^2)$, so interpolation gives $\mathbb{E}(Z_n)_+=\mathbb{E}|Z_n|/2\ge c\sqrt n$. The running maximum has second moment at most $n\sigma^2$: prepend one independent step and take the positive part, which can only decrease the square. The first entropy comparison now gives the stated order for $D_n^*$.

Both $G_n(h)$ and $(Z_n)_+$ are increasing in the independent steps. Their covariance is nonnegative by induction, conditioning on one step at a time and using the one-variable covariance inequality. If $K$ bounds the step magnitudes, stopping at the first exit gives, for $h\ge0$,

$$
 c\sqrt n\,u_n(h)\le\mathbb{E}[(h+Z_n){\bf1}_{G_n(h)}]\le h+K.
$$

At $h=0$ the middle expression is nondecreasing in $n$ and positive at $n=1$. Its corresponding killed second moment is at most $\sigma^2\sum_{j<n}u_j(0)=O(\sqrt n)$, by dropping negative endpoints after each step. Cauchy–Schwarz gives $u_n(0)\ge c/\sqrt n$. The overlap upper bound follows from first crossing at $\log n$.

For the lower bound we need

$$
 R_n=\mathbb{E}\left[{\bf1}_{G_n(0)}\sum_{t=0}^n e^{-Z_t}\right]=O(n^{-1/2}).
$$

Put $B=(\mathbb{E} e^{-Z_1/2}-1)^{-1}>0$ and $V(x)=1+B(e^{K/2}-e^{-x/2})$ on $x\ge0$, zero elsewhere. For $x\ge0$,

$$
 V(x)-\mathbb{E} V(x+Z_1)\ge e^{-x/2}.
$$

Indeed the untruncated formula gives equality and is positive down to $-K$. Thus the expected sum of $e^{-x/2}$ up to exit, from any initial height, is uniformly bounded. For $t\le n/2$, survival after visiting $x$ costs at most $C(1+x)/\sqrt n$ in probability; use $(1+x)e^{-x}\le 2e^{-x/2}$. For the remaining times condition at $\lfloor n/2\rfloor$ and use the uniform sum bound and $u_{\lfloor n/2\rfloor}(0)=O(n^{-1/2})$. This proves the estimate on $R_n$.

Keep a fraction $\delta$ of the input mass on $G_n(0)$ and nothing elsewhere. At time $t$ its prefix load is at most $\delta e^{S_t}$, so the averaged collision energy is at most $\delta^2R_n$. The random flip construction therefore gives overlap at least $\delta u_n(0)-\delta^2R_n$. A fixed sufficiently small $\delta>0$ proves the lower bound.

There is also an exact split at barrier zero. Let $q_0(m)=\mathbb{P}(G_n(0)\mid m)$ and let $\nu_0$ be the mask law $\nu$ tilted by $q_0/u_n(0)$. Substituting this density into relative entropy yields

$$
 \mathbb{E}[-\log q_0\mid G_n(0)]+D(\nu_0\Vert\nu)=-\log u_n(0)=\tfrac12\log n+O(1).
$$

Thus existence of either logarithmic rate implies existence of the other. This identity alone does not determine the split.

In fact the same argument improves the finite entropy converse at criticality:

$$
 D_n^*\ge \mathbb{E} L-\tfrac12\log(n+1)-O(1).
$$

To see this, the first maximum is at $i$ precisely when the prefix sets a strict record there and the remaining $n-i$ steps stay below zero relative to that record. These events involve disjoint independent blocks. Hence the suffix mask conditional on $\tau=i$ has exactly the tilted law above at length $n-i$. The entropy penalty at that time is bounded by $-\log u_{n-i}(0)$ by nonnegativity of relative entropy, so it is at most $\tfrac12\log(n+1)+O(1)$ uniformly in $i$. Average over $i$ in Theorem 1. No approximation to the distribution of the record time is needed for this bound.

### The entropy of the surviving mask
Write $l=\log n$, $A=l^2$, $C=\{L\le A\}$ and $q=\mathbb{P}(C\mid m)$. We first establish

$$
 \mathbb{P}(C)\sim\sqrt{2/\pi}\,A/(\sigma\sqrt n),\qquad
 \mathbb{E}[-\log q\mid C]=\gamma l+o(l). \tag{1}
$$

Couple the centered mask and input walks independently with Brownian motions by strong approximation [[4]](https://arxiv.org/abs/2502.06188). With probability at least $1-O(n^{-10})$ the two errors, including interpolation over unit steps, are $O(l)$. After dividing by $\sigma\sqrt n$ and changing signs, write $B$ for the combined standard Brownian motion and $U=\sqrt\rho B+\sqrt{1-\rho}\,V$ for the standardized mask motion. The event $F=\{\min_{[0,1]}B\ge-\epsilon\}$, $\epsilon=A/(\sigma\sqrt n)$, differs from $C$ with probability $O(l/\sqrt n)$ by reflection. This proves the first estimate. On the common space of the coupled masks the two conditional densities are $q/\mathbb{P}(C)$ and $\mathbb{P}(F\mid U)/\mathbb{P}(F)$. Their $L^1$ distance is $o(1)$ and they are bounded by $O(\sqrt n)$, so their entropies differ by $o(l)$.

For both entropy comparisons we use the following bound on a common probability space. If $f,g$ are densities, then for $T\ge1$,

$$
 |\mathbb{E}[f\log f]-\mathbb{E}[g\log g]|\le 1+(1+\log T)\mathbb{E}|f-g|+\frac{\mathbb{E}[f^2+g^2]}{T}.
$$

Indeed if $x\log x\ge y\log y$ and $x\le1$, the difference is at most one. Otherwise convexity bounds the difference by $(x-y)(1+\log x)$ for $x>1$. Use $\log x\le \log T+x/T$ and interchange $x,y$ if needed. When the sum of the second moments grows at most polynomially, a fixed power of $n+1$ can be taken for $T$, so $L^1$ convergence of the difference suffices on the logarithmic scale.

For the Brownian entropy consider $s=\epsilon^2 l$, $t=1/l$. On $[0,t]$ the density of the gap $\epsilon+B$ conditional on $F$, relative to a Bessel process starting at $\epsilon$, is

$$
 \frac{\epsilon}{J_t}\frac{2\Phi(J_t/\sqrt{1-t})-1}{2\Phi(\epsilon)-1}.
$$

This follows from the positive harmonic function $x$ for Brownian motion killed at zero. The density tends to one in probability and has mean one, hence tends to one in $L^1$. At time $s$ the Bessel laws starting at $\epsilon$ and zero have vanishing total variation distance by the radial Gaussian representation and $\epsilon/\sqrt s\to0$. Thus the middle increments conditional on $F$ can be replaced in total variation by Bessel increments from the process started at zero.

This replacement changes relative entropy by $o(l)$, also after independent Gaussian mixing. The conditional Brownian density is bounded by $1/\mathbb{P}(F)$; the Bessel increment density is at most $1+\mathbb{E}[J_s^{-1}]|B_{t-s}|$ by the same harmonic transform. Their squared $L^2$ norms are polynomial in $n$, and mixing contracts these norms. Thus the same entropy estimate applies.

The full conditional Brownian entropy is $-\log\mathbb{P}(F)=l/2+o(l)$. Its middle increments already have entropy $l/2+o(l)$: the minimum increment of the Bessel path is at least $-l\sqrt s$ with probability tending to one, whereas for Brownian increments this event has probability $O(l\sqrt{s/(t-s)})=n^{-1/2+o(1)}$. Apply data processing to this event. The entropy lost by discarding the outer increments after Gaussian mixing is at most the loss before mixing: use the chain rule and conditional convexity for the independent mixing on the middle and outer parts. Consequently the mask entropy conditional on $F$ relative to its original law is $D_{[s,t]}(Y)+o(l)=(1/2-\gamma)l+o(l)$ by scaling. Now use the identity

$$
 \mathbb{E}[-\log q\mid C]=-\log\mathbb{P}(C)-D(\mathcal L(m\mid C)\Vert\mathcal L(m)).
$$

This proves (1).

The second estimate of (1) also holds with the barrier zero. Here are details since an $O(l)$ coupling error cannot be used at zero. Stop at the first exit from $[-A,0]$, or at $k=\lceil l^8\rceil$ if earlier. Failure to exit has probability $\exp(-\Omega(k/A^2))$ by dividing time into blocks of order $A^2$ and using the central limit theorem. The probability of surviving below zero is of order $n^{-1/2}$ by the one-sided walk estimates below. Conditional on survival, exit is therefore through the lower boundary except on a negligible event. The exit time and overshoot have only polynomially many values in $k$ since the increment alphabet is fixed. Given these values, the two portions are independent and the remaining walk has barrier $A+O(1)$, so (1) applies uniformly to its mask entropy. The prefix contributes $O(\log k)$ on average: the conditional probability of an exit class is at most $O(A)$ times its original probability by the suffix survival bound. The mean negative log of the original class probability is thus at most the class entropy plus $O(\log A)$. For the exceptional no-exit class of conditional probability $\alpha>0$, the log density is at most $-\log\mathbb{P}(\text{survival})+\log(1/\alpha)$, so its weighted contribution is $O(\alpha l)+\alpha\log(1/\alpha)=o(1)$. Mixing the classes costs at most their entropy. This proves the zero-barrier assertion.

### Transfer to overlap
Put $k=\lceil l^8\rceil$, $B_0=A+k|\log(1-a)|$, and let $v$ be the conditional probability given the suffix mask of staying below $B_0$ for a fresh walk of length $n-k$. Then $q\le v$ and $\mathbb{E} v=O(B_0/\sqrt n)$. Define $H_\pm$ by clipping $-\log v\pm25\log l$ to $[0,l]$.

We use the following change of initial barrier, valid for any suffix-mask-measurable $0\le H\le l$ and $c=l$ or $-3l$:

$$
 \mathbb{P}\{\max_{j\le k} S_j\le H,\ \max_{k\le j\le n}S_j\le c\}
 = A^{-1}\mathbb{E}[H\mathbf1_C]+o(l/\sqrt n). \tag{2}
$$

First fix $H=\alpha l$ with $\alpha>0$ and intersect both events with any suffix-mask event. For $h=\alpha l$ or $A$, the law of $-S_k/(\sigma\sqrt k)$ restricted to $\max_{j\le k}S_j\le h$, divided by $h/(\sigma\sqrt k)$, converges to $\sqrt{2/\pi}$ times the Rayleigh law with uniformly integrable first moments. Indeed the strong approximation at length $k$ has error $O(\log k)=o(l)$ except with probability $O(k^{-10})$; sandwich by the two Brownian barriers and apply reflection, whose endpoint density is a difference of normal densities. The joint probability of suffix success and the chosen suffix-mask event (not the success probability conditional on that event), as a function of endpoint $x$, is monotone and at most $C_1(\sqrt k\,x_++A+l)/\sqrt n$ by reflection and the length-$n$ coupling. On compact intervals, after normalization by $\sqrt k/\sqrt n$, integration against these monotone functions is controlled by the uniform difference of the endpoint distribution functions. The tails are negligible by uniform integrability. Replacing $c$ by $A$ translates the argument by $o(1)$ on this scale. This proves the comparison uniformly in the suffix event. Sandwich $H/l$ by a fixed mesh, using monotonicity for the zero bin, and then let the mesh vanish. This gives (2), also with the restriction $H>0$.

The upper bound of Theorem 2 with $H_+$ is at most the left side of (2) with $c=l$, plus $\mathbb{E} e^{-H_+}\le l^{-25}\mathbb{E} v+e^{-l}$. For the lower bound retain the event in (2) with $H_-$ positive and $c=-3l$. For $t<k$ take the test that the suffix after $k$ stays below $B_0$ relative to its starting level; this is necessary because $S_k\ge k\log(1-a)$. For $t\ge k$ take the certain test. The cost is at most $k l^{-25}+(n+1)n^{-3}=o(1)$. Finally $\mathbb{E}[\log(v/q)\mid C]\le\log(\mathbb{E} v/\mathbb{P}(C))=O(\log l)$ by Jensen. Truncation of $-\log v$ at $l$ costs at most $e^{-l}/\mathbb{P}(C)$ in conditional expectation, since $q\le v$. Equations (1) and (2) now give the overlap equivalent.

### Transfer to entropy
Here we justify the sharper $D_n^*=\mathbb{E}[L+\log q_\tau]+O(1)$ used for the logarithmic correction. For either sign of the centered walk the probability of staying below $h\ge0$ for $j$ steps is at most $C(1+h)/\sqrt{j+1}$, and at $h=0$ is of order $1/\sqrt{j+1}$. These bounds follow directly from the stopped moments in Section 2.1.

Fix $0<\theta<1/5$. For a random subtree after $j$ and fixed suffix observations let $W_j$ be its likelihood. Conditional on the mask,

$$
 \mathbb{E}_T W_j^\theta\le\sum_{h\ge0} e^{-(1-\theta)h} q_j(h+1)^\theta,
$$

where $h$ runs over integers. Split candidate paths into bands $[h,h+1)$ of their suffix maximum. The corresponding sublikelihood has reference mean at most $q_j(h+1)$ and support probability at most $e^{-h}$ by first crossing of the aggregate observed-prefix likelihood martingale under the fair reference. Indeed each candidate crossing level $h$ contributes at least $e^h$ to that martingale. Apply Hölder and subadditivity, then use symmetry of fair node flips to pass from the reference average to any fixed observed word.

Split at the first disagreement with the actual path after $i$ common bits. The contribution is at most $2e^{S_i}W_{i+1}$, and the identical path contributes $e^{S_n}$. Put $j=\min(i+1,n)$, and for each possible first maximizer $b$ put

$$
 A_{ib}=\mathbb{E}[\mathbf1_{\{\tau=b\}} e^{-\theta(L-S_i)}\mid m]\le p_b q_b.
$$

The sibling tree is independent of the actual path, but its mask is not. Hölder gives the needed comparison

$$
 \mathbb{E}[A_{ib}(q_j(z)/q_b)^\theta]\le(\mathbb{E} A_{ib})^{1-\theta}(\mathbb{E}[p_b q_j(z)])^\theta,
$$

with zero terms omitted. Write $u=\min(i,b)$, $v=\max(i,b)$, $d=v-u$, $F=((u+1)(n-v+1))^{-1/2}$. Then

$$
 \mathbb{E} A_{ib}\le C_\theta F(d+1)^{-3/2},\qquad
 \mathbb{E}[p_b q_j(z)]\le C F(1+z+d).
$$

For the first inequality partition $L-S_i$ into unit bands starting at $h$. The outer segments each give a one-sided estimate with barrier at most $h+1$, reversing time and sign as necessary. The middle segment must stay nonnegative in the appropriate direction and end in $[h,h+1)$. Use survival on its first third, reversed survival below $h+1$ on the last third and unit-interval concentration on the middle third. Sum the resulting polynomial in $h$ against $e^{-\theta h}$. For the second inequality the masks are disjoint if $i\ge b$. Otherwise drop the constraints from $j$ through $b$ on the auxiliary path and enlarge its remaining barrier by at most $d\max |Z|$, with $Z$ a single increment. The remaining masks are independent of the prefix.

The separation power $3(1-\theta)/2-\theta$ exceeds one and the sum of $F$ for each fixed separation is bounded. Summing these bounds and the exponentially decreasing bands gives $\mathbb{E}_{T,m,X}[(M_n(m,T(X)|_m)/(e^Lq_\tau))^\theta]=O(1)$, where $M_n=dP_T/dQ$. Jensen proves the desired upper bound; Theorem 1 supplies the lower bound.

Finally, conditional on $\tau=i$ the suffix mask is tilted by its survival probability. Thus $\mathbb{E}[-\log q_\tau]$ is the average of the zero-barrier penalty in (1) at length $n-i$, with weights $\mathbb{P}(\tau=i)$. The record and survival bounds give weights at most $C/\sqrt{(i+1)(n-i+1)}$, so $\mathbb{E}\log((n+1)/(n-\tau+1))=O(1)$ by summing over dyadic suffix lengths. Averaging the zero-barrier asymptotic proves Theorem 3.

## References

1. S. Watanabe and M. Hayashi. [Strong Converse and Second-Order Asymptotics of Channel Resolvability](https://arxiv.org/abs/1404.5507). 2014.
2. J. Lehec. [Representation formula for the entropy and functional inequalities](https://arxiv.org/abs/1006.3028). 2013.
3. B. Mallein and P. Miłoś. [Brownian motion and random walk above a quenched random wall](https://arxiv.org/abs/1507.08578). 2018.
4. I. Waudby-Smith, M. Larsson and A. Ramdas. [Nonasymptotic and distribution-uniform Komlós–Major–Tusnády approximation](https://arxiv.org/abs/2502.06188). 2025.

## Lean proof

[TheoremThree](TheoremThree.lean) proves `CriticalSource.theorem_three` for every critical source with $1/2<a<1$. It proves existence of the increment entropy rate, positivity of $\gamma$ and both limits with the normalization $\log n$. Neither the rate nor a Brownian approximation is assumed.

Run `lake exe mathlib/cache get` and `lake build` with the pinned toolchain. `tectonic main.tex` produces `main.pdf`.

[Mask](Mask.lean) proves the shared-mask entropy converse. [Packing](Packing.lean), [Capacity](Capacity.lean), [HashFamily](HashFamily.lean), [Energy](Energy.lean), [Average](Average.lean) and [Barrier](Barrier.lean) supply the clipping and averaging arguments. [CriticalOverlap](CriticalOverlap.lean) proves `entropy_sandwich`, `packing_lower`, `packing_upper` and `barrier_sandwich` for arbitrary lengths. [OptEntropy](OptEntropy.lean) and [OptPacking](OptPacking.lean) prove attainment and the full optimum inequalities in Theorem 1. `entropy_diffusion` transfers any square-root limit of the expected peak to the optimal divergence.

[CriticalSource](CriticalSource.lean) identifies the joint erasure and input law with a centered finite walk. [Walk](Walk.lean), [Endpoint](Endpoint.lean), [Association](Association.lean) and [Survival](Survival.lean) prove one-sided survival bounds. [Occupation](Occupation.lean) bounds the exponential occupation sum on surviving paths. [CriticalRates](CriticalRates.lean) proves `CriticalSource.critical_entropy_order` and `CriticalSource.critical_overlap_bounds` for the actual optima. In particular, the bounds in Section 2.1 require no approximation or limiting hypotheses.

For Theorem 3, [Transfer](Transfer.lean) proves the survival-entropy identity and the transfer from suffix lengths to record times. `overlap_limit` proves convergence given matching probability bounds on the two barriers. [DensityTransfer](DensityTransfer.lean) proves the exact zero-barrier split, its unconditional total logarithmic coefficient $1/2$ and the equivalence of the two rate limits. It also proves entropy stability on varying probability spaces under polynomial second moments, and the existence of a real-time window rate given superadditivity and linear bounds. [RecordPrefix](RecordPrefix.lean), [RecordSuffix](RecordSuffix.lean) and [MaskSplit](MaskSplit.lean) split the actual source and mask at the record. [Arcsine](Arcsine.lean) controls the logarithmic loss at a random suffix length. [RecordRate](RecordRate.lean) proves the finite one-half converse `entropy_half_bound` and transfers any zero-barrier mask rate to the exact first-maximum correction in `corrected_rate`.

[LocalizedEntropy](LocalizedEntropy.lean) proves `entropy_excess`: the difference between the optimum and the first-record converse is $o(\log n)$, without a rate assumption. [OrderedEntropy](OrderedEntropy.lean) orders competitors by their peak and [RecordLikelihood](RecordLikelihood.lean) changes the suffix law at the realized record. With probability tending to one, all times within $2\log(n+1)$ of the peak lie within $\lceil\log^{24}(n+1)\rceil$ steps of the record. [ReturnBound](ReturnBound.lean) controls a late return by restarting at its first occurrence, and [PeakWindow](PeakWindow.lean) sums over the earlier visit. This gives `entropy_of_mask_rate` without assuming an encoder construction. It does not give the stronger bounded error in Section 2.4.

[SharpSurvival](SharpSurvival.lean) proves the first limit in (1). [ScoreLaw](ScoreLaw.lean) standardizes the actual finite step law, [KmtCompare](KmtCompare.lean) compares all prefix sums with Gaussian sums, and [BrownianGrid](BrownianGrid.lean) bounds the sampling error in the reflection formula. The resulting probability bounds hold simultaneously at all heights.

[ClippedLimit](ClippedLimit.lean) proves both instances of (2), including the positive-height restriction. Instead of a Rayleigh limit, [StripComparison](StripComparison.lean) stops the walk at the first exit from the strip. [EndpointEnvelopes](EndpointEnvelopes.lean) bounds the continuation at every possible exit time and overshoot by two tests on the same suffix. [TestWidth](TestWidth.lean) shows that their difference is negligible after averaging over the suffix.

[ZeroSmoothing](ZeroSmoothing.lean) compares the suffix laws given survival at zero and at the higher barrier. The factor from reaching the upper edge of the strip cancels on normalization. [CommonRate](CommonRate.lean) proves `optima_of_largeCost`: the high-barrier information rate alone gives both optimal asymptotics.

[GaussianTransfer](GaussianTransfer.lean) couples the input and mask separately. [PathSampling](PathSampling.lean) bounds the change of conditional information between integer and continuous monitoring. [ContinuousRate](ContinuousRate.lean) reduces both limits to the entropy rate of the first Brownian motion under joint survival.

The formal proof uses many windows of fixed logarithmic length in place of one growing middle interval. [WindowIntegral](WindowIntegral.lean) computes the conditional density on a window by integrating out the past and future. [InteriorLimit](InteriorLimit.lean) proves convergence against bounded measurable tests. [BesselIncrements](BesselIncrements.lean) constructs the Bessel increments by the Doob transform of killed Brownian motion with the Maxwell entrance law at time one. [MixedEntropy](MixedEntropy.lean) identifies the resulting variational quantity with the relative entropy of the mixed increments.

[BlockSums](BlockSums.lean) bounds the information in the observed path and the conditional information in the other path separately. [ComplementPrice](ComplementPrice.lean) gives tests whose combined rate approaches the full survival cost. [EntropyRate](EntropyRate.lean) proves that the observed rate equals the increment rate and that the conditional rate is strictly positive. The proof does not need the two quantitative bounds on $\gamma$ preceding Theorem 3.
