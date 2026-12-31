#set document(title: "Subexponential lists preserve the zero-error capacity of the adversarial Z-channel with feedback", author: "Daniel Berlin")
#set page(paper: "us-letter", margin: (x: 1.01in, y: 0.91in), numbering: "1")
#set text(size: 11pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.61em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let lg = math.op("log")
#let cap = math.cal("M")
#align(center)[#text(size: 19pt, weight: "bold")[Subexponential lists preserve the zero-error capacity \ of the adversarial Z-channel with feedback]

Daniel Berlin#footnote[The finite converse is formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/feedback-converse")[github.com/dberlin/random-agent-research/tree/main/feedback-converse].] \
17 December 2026]

*Abstract.* In $n$ binary transmissions an adversary may change at most $t$ ones to zeros, and the sender learns each received bit before sending the next. For $t/n -> tau in [0,1]$, Deppe, Lebedev, Maringer and Polyanskii [1] achieved the unique-decoding rate
$ R(tau)=(1+tau) lg frac(2,1+tau)+tau lg tau $
and conjectured that it is optimal. We prove their conjecture even for zero-error decoding with lists of size $L=2^(o(n))$. For every $0<=t<=n$ the number of messages is at most $L 2^(n R(t/n)+O(sqrt(n) lg(n+1)))$ for $n>=1$. The proof selects a received prefix and partitions the surviving messages by the exact number of errors charged to each. A binomial potential bounds the contribution of every class. We adapt the constant-weight construction of [1] to obtain the matching lower bound at every sufficiently large length.

= Introduction

Let $S$ be a finite message set. For each $x in S$ an encoding rule $f_x$ maps any previously received word $w$ to the next input bit. At each step the received bit must be at most the transmitted bit. A strict decrease costs one error. A word is _compatible_ with $x$ if all steps are allowed and the total cost is at most $t$. We require every length-$n$ received word to be compatible with at most $L$ messages. Equivalently, a decoder may return a list of at most $L$ messages and must include the actual message on every allowed execution. No efficiency restriction is imposed. Logarithms are to base two.

Write $cap(n,t,L)$ for the largest possible message count. The rules are deterministic; the guarantee is worst case, not an average over noise or coins. In particular the sender may react to the entire received history and there need not be a fixed codeword for a message. The same model describes adaptive yes/no questions with at most $t$ lies, all changing yes to no: ask whether $x$ belongs to $\{z:f_z (w)=1\}$.

#set math.equation(numbering: "(1)")
*Theorem 1 (finite converse).* For $n,t >= 0$, $L >= 1$ and $b >= 1$, all integers,
$ cap(n,t,L) <= L (b+1)^floor(n/b) P_b (n,t), quad
  P_b (h,e) = frac(2^(h+e) (h+1)^b (e+1)^b, binom(h+e,e)). $ <finite>

*Theorem 2 (rate).* Suppose $0 <= t_n <= n$, $t_n/n -> tau$, and $L_n >= 1$ with $lg L_n = o(n)$. Then
$ lim_(n -> infinity) frac(lg cap(n,t_n,L_n),n) = R(tau)
  := (1+tau) lg frac(2,1+tau) + tau lg tau, $ <rate>
with $0 lg 0 = 0$. In particular the limit holds for $L_n=1$ and $t_n=ceil(tau n)$.

#pagebreak()
= A block with a common error count

At some point let $h$ symbols and $e$ errors remain. Initially all messages have the same budget; our restriction at each block will preserve this property. Let $s$ be their number. Fix $0 <= a <= 1$. For a prefix $w$ let $j_x (w)$ be the number of decreases along message $x$'s execution. Give $x$ weight $a^(j_x (w))$ if no forbidden increase occurred, zero otherwise. Use $0^0=1$. Write $W(w)$ for the sum of these weights. We do not discard messages on the basis of budget during this calculation.

*Lemma 3 (one prefix).* For every block length $b <= h$ there is a received prefix $w$ of length $b$ with
$ s <= (2-a)^b W(w). $

*Proof.* For each prefix $v$,
$ W(v 0) + (1-a) W(v 1) = W(v). $
A message sending zero contributes its entire weight through the first child. A message sending one contributes the fractions $a$ and $1-a$ through the two terms. Thus one child has weight at least $W(v)/(2-a)$. Start with $W(emptyset)=s$ and take such a child $b$ times. #h(1fr) $square$

*Lemma 4 (restriction).* If $b <= min(h,e)$ then
$ cap(h,e,L) <= (2-a)^b sum_(j=0)^b a^j cap(h-b,e-j,L). $ <block>

*Proof.* Choose the prefix from Lemma 3. Partition its legal messages by their exact error count $j$. In any one class fix this received prefix in every encoding rule, leaving a feedback code for the remaining $h-b$ uses. Every suffix with at most $e-j$ errors for a message in the class gives a legal full word with at most $e$ errors for that message. The suffix list bound is therefore still $L$. The contribution of the class to $W(w)$ is at most $a^j cap(h-b,e-j,L)$. Summing proves the claim. #h(1fr) $square$

The prefix need not be typical for any noise distribution. Nor does the decoder have to know $j$: we restrict the message set only for the upper bound. This avoids assuming that the number of errors is a function of the received word. Such an assumption would fail already for the one-symbol output zero.

= Paying for a block

The uncorrected part $A(h,e) = 2^(h+e)/binom(h+e,e)$ of the potential has adjacent ratios
$ frac(A(h,e),A(h-1,e)) = frac(2h,h+e), quad
  frac(A(h,e),A(h,e-1)) = frac(2e,h+e) $
whenever the indicated coordinate is positive. These ratios sum to two. This suggests using their values at block start as the two factors $2-a$ and $a$ in @block. The following estimate pays for keeping them fixed while both coordinates decrease.

#pagebreak()
*Lemma 5 (block estimate).* Let $b <= e < h$ and $a=2e/(h+e)$. For $0 <= j <= b$,
$ (2-a)^b a^j P_b (h-b,e-j) <= P_b (h,e). $ <price>

*Proof.* Along any route from $(h,e)$ to $(h-b,e-j)$, consider a step decreasing the first coordinate from $u$ to $u-1$ with current second coordinate $v$. Its corrected ratio is
$ frac(P_b (u,v),P_b (u-1,v)) = frac(2u,u+v) (1+1/u)^b
  >= frac(2(u+b),u+v) >= frac(2h,h+e). $
The first inequality is Bernoulli's; the last uses $u+b >= h$ and $u+v <= h+e$. The same proof for a step in the other coordinate gives at least $2e/(h+e)$ since $v+b >= e$ before such a step. Multiplication telescopes. #h(1fr) $square$

*Proof of Theorem 1.* Induct on $floor(h/b)$. If $e >= h$, the all-zero word is compatible with every message, and $P_b (h,e) >= 1$ by $binom(h+e,e) <= 2^(h+e)$. If $e < b$, taking no errors gives at most $L 2^h$ messages. This suffices because
$ binom(h+e,e) = product_(i=1)^e (1+h/i) <= (h+1)^e <= (h+1)^b. $
These cases include $h < b$. Otherwise $b <= e < h$. Use @block with $a=2e/(h+e)$. By induction each summand, including the common factor $(2-a)^b$, is bounded by
$ L (b+1)^(floor(h/b)-1) (2-a)^b a^j P_b (h-b,e-j)
  <= L (b+1)^(floor(h/b)-1) P_b (h,e) $
by Lemma 5. There are $b+1$ terms. #h(1fr) $square$

= Rate and comparison with prior work

Take $b=ceil(sqrt(n))$ for $n >= 1$. The logarithm of the correction in @finite is $O(sqrt(n) lg(n+1))$ uniformly for $0 <= t <= n$. If $H(p)=-p lg p -(1-p)lg(1-p)$, the binomial estimate
$ N H(k/N) - lg(N+1) <= lg binom(N,k) <= N H(k/N) $
follows because the mass at $k$ in a binomial law with parameter $k/N$ is maximal and hence lies between $1/(N+1)$ and one. This includes the point masses at the endpoints. Thus
$ lg cap(n,t,L) <= lg L + n R(t/n) + O(sqrt(n) lg(n+1)), $
since $(1+u)(1-H(u/(1+u)))=R(u)$. Continuity proves the upper bound in Theorem 2. In particular a rate excess of any fixed positive size requires exponentially large lists.

#pagebreak()
Deppe, Lebedev, Maringer and Polyanskii [1, Theorem 1] achieve @rate for unique decoding in their limsup convention. Their sphere-packing upper bound [1, Theorem 3] counts possible outputs after a prefix of zeros. Theorem 2 matches their lower bound, as conjectured in [1, Section V]. Polyanskii and Zhang [2, Section VII-C] obtain the same expression by optimizing the large-list rate _without_ feedback. Their constant-weight reduction classifies fixed codewords, which the adaptive model does not supply. Here we classify messages only after choosing a received prefix. The ordered threshold restriction of the question game is treated in [3].

= Achievability for every sufficiently large length

We include an argument using the constant-weight partition and final weight code of [1]. It avoids relying on a choice of subsequence for the lower bound. Fix $0 < tau < 1$, put $a=2tau/(1+tau)$ and $d=2-a$. Thus $d a <= 1$. Fix an integer block length $b$. Let $p$ be a mode of a binomial law with $b$ trials and success probability $1/d$. Set $B=binom(b,p)$, $A=B$, and $K=2(b+1)$. The following bounds hold for $0 <= j <= p$:
$ B (1-a)^(b-p) >= d^b/(b+1), quad binom(b-p+j,j) a^j (1-a)^(b-p) <= 1. $ <modes>
The first follows by evaluating the modal probability, the second by bounding a binomial probability by one.

Keep a common ordered set of $m$ survivors with $h$ uses and at most $e$ errors left, initially $(n,t_n)$. Start with
$ M = floor(frac(d^n a^(t_n), d^(A+b) K^floor(n/b))). $
We may assume $n-t_n>A$ and $M>=1$ for sufficiently large $n$ after taking $b$ large enough, since $R(tau)>0$. While $m>A$ and $h-e>A+b$, split the messages as evenly as possible among the $B$ binary addresses of length $b$ and weight $p$. Send the address of the actual message's group. Both parties learn the received block and hence the number $j <= min(p,e)$ of decreases from its weight. Keep all groups whose address could have produced that block. There are $binom(b-p+j,j)$ possible addresses: restore $j$ ones among the received zeros. By @modes,
$ m' <= ceil(m/B) binom(b-p+j,j) <= frac(K m, d^b a^j). $
Both parties know the surviving set, and $h-e>A$ is invariant because one block decreases this difference by at most $b$.

After $k$ blocks, multiplication of the bounds gives
$ m <= frac(M K^k d^h a^e, d^n a^(t_n)) <= frac(d^h a^e, d^(A+b)). $
If $h-e <= A+b$, the last expression is at most one because $d^h a^e=d^(h-e)(d a)^e$. Thus in either stopping case $m<=A<h-e$. Number the survivors from zero. Send ones until the required index has been received as a count of ones, then zeros. At most $e$ attempts are lost, so there is enough time and the received weight identifies the message uniquely.

#pagebreak()
For fixed sufficiently large $b$, the limit inferior of the rate is at least
$ lg d + tau lg a - frac(lg K,b) = R(tau)-frac(lg(2(b+1)),b). $
Take $b$ arbitrarily large _after_ taking the limit inferior. The constants $A$ and $d^(A+b)$ need not be uniform in $b$. At $tau=0$, use any fixed positive error fraction instead and let it decrease to zero; a code remains correct with fewer errors. At $tau=1$, one message suffices for the lower bound. This completes Theorem 2. #h(1fr) $square$

= Formal verification

The Lean development proves the finite converse from encoding rules on received histories. `Decodes` bounds the number of compatible messages for each output. `Population.lean` proves the prefix, partition and continuation bounds. `Potential.lean` proves the block estimate and the terminal estimate for fewer than $b$ remaining errors. In `FeedbackConverse.lean`, `converse` proves @finite for every positive block length.

*Finite rate form.* `mode_bound` bounds the binomial sum by its largest term times the number of terms. With $a=2t/(n+t)$ and $0 <= t <= n$, $n>0$, `rate_converse` thus permits replacing $2^(n+t)/binom(n+t,t)$ in @finite by $(n+t+1) (2-a)^n a^t$. The power product is exactly $2^(n R(t/n))$ and equals the threshold in [3].

= References
#let refitem(i, authors, title, url) = block(above: 0.5em, below: 0.5em)[\[#i\] #authors #link(url)[#emph(title)] ]
#refitem(1, "C. Deppe, V. Lebedev, G. Maringer and N. Polyanskii.", "Coding with Noiseless Feedback over the Z-channel. arXiv:2007.04026v2, 2021.", "https://arxiv.org/abs/2007.04026v2")
#refitem(2, "N. Polyanskii and Y. Zhang.", "Codes for the Z-channel. arXiv:2105.01427v3, Section VII-C.", "https://arxiv.org/abs/2105.01427v3")
\[3\] _Distinct threshold queries attain the feedback list rate for the adversarial Z-channel._
