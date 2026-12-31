#let author = "Daniel Berlin"
#let title = "Dimension-Free Truncated Fourier Entropy–Influence Inequality and Square-Root FEI Bounds"
#set document(title: title, author: author)
#set page(paper: "us-letter", margin: (x: 0.90in, y: 0.74in), numbering: "1")
#set text(size: 10.1pt, font: "Libertinus Serif")
#set par(justify: true, leading: 0.52em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 10.7pt)
#show heading.where(level: 3): set text(size: 10.1pt)

#let RR = $bb(R)$
#let ZZ = $bb(Z)$
#let FF = $bb(F)$
#let EE = $bb(E)$
#let Pr = $op("Pr")$
#let Var = $op("Var")$
#let atanh = $op("atanh")$
#let avgDepth = $op("avgDepth")$
#let aUC = $op("aUC")$
#let ind = $bold(1)$
#let fhat = $hat(f)$
#let calC = $cal(C)$

#align(center)[
  #text(size: 14.5pt, weight: "bold", hyphenate: false)[
    Dimension-Free Truncated Fourier Entropy–Influence Inequality \
    and Square-Root FEI Bounds
  ]

  #v(0.35em)
  #author#footnote[The truncated and square-root bounds are formalized in Lean. Lean source: #link("https://github.com/dberlin/random-agent-research/tree/main/truncated-fei-sqrt")[github.com/dberlin/random-agent-research/tree/main/truncated-fei-sqrt].] \
  27 December 2026
]

#v(0.45em)

*Abstract.* The Fourier Entropy–Influence (FEI) conjecture of Friedgut and Kalai (1996) posits that the Shannon entropy $H(fhat^2)$ of the squared Fourier spectrum of every Boolean function $f : {-1, 1}^n -> {-1, 1}$ is bounded by a universal constant times its total influence $I(f)$. We establish three unconditional, dimension-free inequalities connecting Fourier entropy, coordinate influences, and spectral tail structure:
(1) *Dimension-free truncated FEI (Theorem 1):* Combining Bonami–Beckner hypercontractivity on coordinate derivatives with truncated Shannon-entropy subadditivity, we prove that for every Boolean function $f$ (with no degree hypothesis), every real $t >= 1$, and every $delta in (0, 1)$,
$ sum_(|S| <= t) fhat(S)^2 log_2 (1 / fhat(S)^2) <= (c(delta)(t - 1) + c_0(delta)) I(f), $
where $c(delta) = ((1 + delta) / (1 - delta)) log_2 (1 / delta)$ and $c_0(delta) = 2 / (ln 2) + 2 / ((1 - delta) e ln 2)$; at $delta = 1\/2$ this yields $(3(t - 1) + 5.00835) I(f)$ independently of $n$.
(2) *Sharpened square-root FEI with zero asymptotic additive constant (Theorem 2):* For every nonconstant Boolean function $f$ with $M(f) := max_(fhat(S) != 0) log_2 (1 / fhat(S)^2)$, we combine a size-biased hypercontractive moment-generating-function bound, an exact pointwise concave envelope, and a truncated Gibbs reference measure to prove
$ H(fhat^2) <= (sqrt(2 / (ln 2) M(f)) + 1 / (ln 2)) I(f) <= (1.6987 sqrt(M(f)) + 1.4427) I(f) $
for all $M(f) >= 0$, and $H(fhat^2) <= (sqrt(2 / (ln 2) M(f)) + 3.20 / sqrt(M(f))) I(f)$ for all $M(f) > 0$ (zero additive constant asymptotically). This improves by a full factor of $2$ in the leading constant over threshold splitting via Theorem 1 and quadratically improves the elementary bound $(M(f) + 1 / (ln 2)) I(f)$ unconditionally across all $I(f)$. Whereas Shmalo (Nov 2026, Zenodo 24453740) already established $O(log d) dot I(f)$ for bounded real-degree-$d$ functions (and hence ordinary decision trees), Theorem 2 applies to complexity classes that do *not* control real degree: it yields $(2.4023 sqrt(g) + 1.4427) I(f)$ for Fourier granularity $g$ (beating $(2 g + 1 / (ln 2)) I(f)$ for all $g >= 2$), $(2.4023 sqrt(D_xor - 1) + 1.4427) I(f)$ for parity decision tree depth $D_xor >= 1$, and $(2.4023 sqrt(ceil(log_2 s) - 1) + 1.4427) I(f)$ for Fourier $s$-sparse functions ($s >= 2$). We calibrate precisely when these bounds outperform both the dimension-dependent bound $I(f) log_2 n + O(I(f))$ (namely $M(f) lt.tilde ((ln 2) / 2)(log_2 n)^2$) and non-influence-scaled bounds such as $2 aUC^xor (f)$, $O(R^xor (f))$, and $log_2 s$ (namely $I(f) << sqrt(D_xor)$ or $I(f) << sqrt(log s)$).
(3) *High-degree influence refinement of Li–Han (Theorem 3):* We strictly refine the recent inequality of Li and Han (2025) by replacing full coordinate influences $I_i (f)$ in the logarithmic term with high-degree influences $r_i^((t)) = sum_(|S| > t, i in S) fhat(S)^2$ at an additive cost of $(3(t - 1) + 5.00835) I(f)$.

= Introduction, notation, and main results

For a Boolean function $f : {-1, 1}^n -> {-1, 1}$, its Fourier expansion is $f(x) = sum_(S subset.eq [n]) fhat(S) chi_S (x)$, where $chi_S (x) := product_(i in S) x_i$ and $fhat(S) := EE_(x ~ {-1, 1}^n) [f(x) chi_S (x)]$. By Parseval's identity, $p_S := fhat(S)^2$ defines a probability distribution on $2^([n])$ (the *spectral distribution* of $f$). Its *Fourier entropy* (in bits, with $0 log_2 (1\/0) := 0$) and *total influence* are
$ H(fhat^2) := sum_(S subset.eq [n]) fhat(S)^2 log_2 (1 / fhat(S)^2), quad I(f) := sum_(i=1)^n I_i (f) = sum_(S subset.eq [n]) |S| fhat(S)^2, $
where $I_i (f) := sum_(S in.rev i) fhat(S)^2 = Pr_x [f(x) != f(x^(xor i))]$ is the influence of coordinate $i$, and $Var(f) = 1 - fhat(emptyset)^2 = sum_(S != emptyset) fhat(S)^2 <= I(f)$. We also write $H_("nats")(fhat^2) := (ln 2) H(fhat^2)$ for the spectral entropy in nats.

The *Fourier Entropy–Influence (FEI) conjecture* of Friedgut and Kalai \[1\] asserts that there exists a universal constant $C > 0$ such that $H(fhat^2) <= C dot I(f)$ for every Boolean function $f$. While FEI has been verified for specific structured classes—including symmetric functions and read-once formulas \[3\], read-$k$ decision trees \[5, 7\], linear threshold functions, and plateaued functions—general influence-scaled bounds for classes whose real degree is unbounded have remained linear in structural parameters or logarithmic in the ambient dimension $n$.

== Context and positioning against prior art

Four distinct families of upper bounds on $H(fhat^2)$ appear in the literature, and our results occupy a sharp, complementary regime:
1. *Coordinate-influence and dimension-dependent bounds:* Xiao Han \[9\] proved $H(fhat^2) <= O(I(f) + sum_(i=1)^n I_i (f) log_2 (1 / (I_i (f))))$, and Peijie Li and Guangyue Han \[10\] sharpened this via an information-theoretic proof to the exact constants $C_1 = C_2 = 1$ in nats:
   $ H(fhat^2) <= 1 / (ln 2) I(f) + sum_(i=1)^n I_i (f) log_2 (1 / (I_i (f))). $
   By Jensen's inequality on $x |-> x log_2 (1\/x)$, this yields the elementary dimension-dependent bound $H(fhat^2) <= I(f) log_2 (n / (I(f))) + I(f) / (ln 2) = I(f) log_2 n + O(I(f))$ (matching level-counting).
2. *Bounded real-degree and ordinary decision-tree bounds:* Shmalo \[12\] proved that every Boolean function of real degree at most $d$ satisfies $H(fhat^2) <= C_d dot I(f)$ with $C_d <= 2 log_2 (d / ln d) + 2 + 2 / (e ln 2)$ (which also covers ordinary decision trees of depth $D$ since $deg_RR (f) <= D(f)$). Earlier, Wan, Wright, and Wu \[5\] proved $H(fhat^2) <= 12 avgDepth(T) dot I(f)$ for $I(f) >= 1$ and $9 k dot I(f)$ for read-$k$ decision trees (improved to $O(sqrt(k)) I(f)$ by Shalev \[7\]). Crucially, *none* of Fourier granularity $g(f)$, parity decision tree depth $D_xor (f)$, or Fourier sparsity $s$ controls real degree: for example, the $n$-variable parity $chi_([n])$ has $g = 0$, $D_xor = 1$, and $s = 1$, yet $deg_RR = n$. Likewise, Keller, Mossel, and Schlank \[4\] studied biased FEI and functions with extremely small high-level Fourier weight, without obtaining a general dimension-free truncated FEI inequality $O(t) I(f)$.
3. *Linear influence-scaled parameter bounds:* For any nonconstant $f$ with $M(f) := max_(fhat(S) != 0) log_2 (1 / fhat(S)^2)$, Poincaré's inequality immediately yields $H(fhat^2) <= (M(f) + 1 / (ln 2)) I(f)$, which is linear in $M(f)$ (and hence linear in granularity $g(f)$, parity decision tree depth $D_xor$, and $log_2 s$).
4. *Non-influence-scaled complexity bounds:* Chakraborty, Kulkarni, Lokam, and Saurabh \[6\] bounded $H(fhat^2)$ by average parity decision tree depth; Arunachalam, Chakraborty, Koucký, Saurabh, and de Wolf \[8\] proved $H(fhat^2) <= 2 aUC^xor (f) <= 2 D_xor (f)$; Paraashar and Saurabh \[11\] proved $H(fhat^2) = O(log(1 + ||fhat||_(1, 1\/3))) = O(R^xor (f))$; and for Fourier $s$-sparse functions, $H(fhat^2) <= log_2 s$ trivially.

Table 1 summarizes our bounds and delineates the exact parameter regimes in which each theorem improves on prior benchmarks.

#block(breakable: false)[
#align(center)[
#set text(size: 8.1pt)
#set par(justify: false)
#table(
  columns: (1.32in, 1.68in, 1.78in, 1.72in),
  align: (left, left, left, left),
  stroke: 0.4pt,
  inset: 3.4pt,
  [*Function class / quantity*], [*Prior benchmark*], [*Our bound*], [*Regime where ours wins*],
  [Truncated level $<= t$], [— (dimension-dependent $I log n$)], [$(3(t - 1) + 5.00835) I(f)$ (Thm 1)], [Dimension-free for all $n, t >= 1$; no degree hypothesis],
  [General $M(f)$], [$(M(f) + 1.4427) I(f)$ (elementary)], [$(1.6987 sqrt(M(f)) + 1.4427) I(f)$ (Thm 2)], [All $M(f) >= 3$; beats $I log n$ when $M lt.tilde 0.3466 (log_2 n)^2$],
  [Granularity $g$ (unbounded $deg_RR$)], [$(2 g + 1.4427) I(f)$ (Li–Han / elem.)], [$(2.4023 sqrt(g) + 1.4427) I(f)$ (Cor. 2.1)], [Unconditionally for all $g >= 2$],
  [Parity DT depth $D_xor >= 1$ (unbounded $deg_RR$)], [$(2 D_xor - 2 + 1.44) I(f)$; $2 D_xor$ (\[8\]); $O(R^xor)$ (\[11\])], [$(2.4023 sqrt(D_xor - 1) + 1.4427) I(f)$ (Cor. 2.1)], [Beats linear-$I$ for $D_xor >= 3$; beats \[8, 11\] when $I << sqrt(D_xor)$],
  [Fourier $s$-sparse ($s >= 2$, unbounded $deg_RR$)], [$(2 ceil(log_2 s) - 2 + 1.44) I(f)$; $log_2 s$], [$(2.4023 sqrt(ceil(log_2 s) - 1) + 1.4427) I(f)$ (Cor. 2.1)], [Beats linear-$I$ for $s >= 5$; beats $log_2 s$ when $I << sqrt(log s)$],
  [High-degree tail], [$I / (ln 2) + sum_i I_i log_2 (1 / I_i)$ (\[10\])], [$(3(t - 1) + 5.00835) I + sum_i r_i^((t)) log_2 (e / r_i^((t)))$ (Thm 3)], [Strictly refines \[10\] whenever $r_i^((t)) << I_i$],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 1:* Summary of main inequalities and exact regime comparisons. (For bounded real degree $d$ and ordinary decision trees, Shmalo \[12\] gives the stronger $O(log d) dot I(f)$ bound.)]
]
]

== Main theorems

*Theorem 1 (Dimension-Free Truncated Fourier Entropy–Influence Inequality).* _For every Boolean function $f : {-1, 1}^n -> {-1, 1}$, every real number $t >= 1$, and every $delta in (0, 1)$,_
$ sum_(|S| <= t) fhat(S)^2 log_2 (1 / fhat(S)^2) <= (c(delta)(t - 1) + c_0(delta)) I(f), $
_where_
$ c(delta) := (1 + delta) / (1 - delta) log_2 (1 / delta), quad c_0(delta) := 2 / (ln 2) + 2 / ((1 - delta) e ln 2). $
_In particular, setting $delta = 1\/2$ gives $c(1\/2) = 3$ and $c_0(1\/2) = (2 + 4\/e) / (ln 2) = 5.008341... < 5.00835$, so for all $n >= 1$ and all real $t >= 1$,_
$ sum_(|S| <= t) fhat(S)^2 log_2 (1 / fhat(S)^2) <= (3(t - 1) + 5.00835) I(f). $

Combining Theorem 1 with Markov's inequality on the tail $|S| > t$ already yields a square-root FEI bound $H(fhat^2) <= (2 sqrt(3 M(f)) + 2.0084) I(f) approx (3.4641 sqrt(M(f)) + 2.0084) I(f)$ (Remark 3.1). Our second theorem cuts the leading constant by a full factor of $2$ and eliminates the additive constant asymptotically by pairing a size-biased hypercontractive MGF bound and an exact pointwise concave envelope with a truncated Gibbs reference measure.

*Theorem 2 (Sharpened Square-Root FEI Bound via $M(f)$).* _For every nonconstant Boolean function $f : {-1, 1}^n -> {-1, 1}$, let $M(f) := max_(S subset.eq [n] : fhat(S) != 0) log_2 (1 / fhat(S)^2) >= 0$, and let $M >= M(f)$ be any upper bound on the maximum self-information. Then:_
1. _For all $M >= 0$,_
   $ H(fhat^2) <= (sqrt(2 / (ln 2) M) + 1 / (ln 2)) I(f) <= (1.6987 sqrt(M) + 1.4427) I(f). $
2. _For all $M > 0$ (zero additive constant asymptotically),_
   $ H(fhat^2) <= (sqrt(2 / (ln 2) M) + 3.20 / sqrt(M)) I(f), $
   _where $sqrt(2 / (ln 2)) = 1.698643...$. Equivalently, in nats with $M' := M ln 2$, $H_("nats")(fhat^2) <= (sqrt(2 M') + 1) I(f)$ for all $M' >= 0$ and $H_("nats")(fhat^2) <= (sqrt(2 M') + 1.8446 / sqrt(M')) I(f)$ for all $M' > 0$._

Recall that the *Fourier granularity* of $f$ is $g(f) := min {g in ZZ_(>= 0) : 2^g fhat(S) in ZZ "for all" S subset.eq [n]}$, so every nonzero Fourier coefficient satisfies $|fhat(S)| >= 2^(-g(f))$ and hence $M(f) <= 2 g(f)$.

*Corollary 2.1 (Granularity, Parity Decision Trees, and Fourier Sparsity).* _Let $f : {-1, 1}^n -> {-1, 1}$ be nonconstant. Writing $A := 2 / sqrt(ln 2) = 2.402245... < 2.4023$:_
1. _*Granularity $g = g(f) >= 0$:* $H(fhat^2) <= (A sqrt(g) + 1 / (ln 2)) I(f) <= (2.4023 sqrt(g) + 1.4427) I(f)$._
2. _*Parity decision tree depth $D_xor >= 1$:* Since $g(f) <= D_xor - 1$, $H(fhat^2) <= (A sqrt(D_xor - 1) + 1 / (ln 2)) I(f)$._
3. _*Fourier $s$-sparse ($s >= 2$):* Since $g(f) <= ceil(log_2 s) - 1$ _\[13\]_, $H(fhat^2) <= (A sqrt(ceil(log_2 s) - 1) + 1 / (ln 2)) I(f)$ (and $H(fhat^2) = 0$ for $s = 1$)._

_In each case, when the parameter inside the square root is positive, Theorem 2(2) replaces $+ 1 / (ln 2)$ by $+ 2.27 / sqrt(g)$ (resp. $+ 2.27 / sqrt(D_xor - 1)$, $+ 2.27 / sqrt(ceil(log_2 s) - 1)$)._

*Theorem 3 (High-Degree Influence Refinement of Li–Han).* _For every Boolean function $f : {-1, 1}^n -> {-1, 1}$ and every real $t >= 1$, define the high-degree coordinate influences $r_i^((t)) := sum_(|S| > t, i in S) fhat(S)^2$ and $I_(> t)(f) := sum_(i=1)^n r_i^((t)) = sum_(|S| > t) |S| fhat(S)^2$. With the convention $0 log_2 (e\/0) := 0$,_
$ H(fhat^2) <= (3(t - 1) + 5.00835) I(f) + sum_(i=1)^n r_i^((t)) log_2 (e / r_i^((t))) <= (3 t + 2.00835) I(f) + I_(> t)(f) log_2 ((e n) / (I_(> t)(f))). $

= Proof of Theorem 1: Dimension-free truncated FEI

*Proof of Theorem 1.* Write $p_S := fhat(S)^2$ and split the truncated entropy into the empty-set and nonempty contributions:
$ sum_(|S| <= t) p_S log_2 (1 / p_S) = p_emptyset log_2 (1 / p_emptyset) + sum_(1 <= |S| <= t) p_S log_2 (1 / p_S). $
If $f$ is constant, both sides equal $0$. Assume $f$ is nonconstant.

*Step 1 (Empty-set term).* For every $p in (0, 1]$, $ln(1\/p) = ln(1 + (1 - p) / p) <= (1 - p) / p$, so $p log_2 (1\/p) <= (1 - p) / (ln 2)$ (and this holds trivially at $p = 0$). Applying this to $p_emptyset = 1 - Var(f)$ and using Poincaré's inequality $Var(f) <= I(f)$ gives
$ p_emptyset log_2 (1 / p_emptyset) <= Var(f) / (ln 2) <= I(f) / (ln 2). $

*Step 2 (Truncated distribution and subadditivity).* Define a probability distribution $tilde(mu)$ on $2^([n])$ by $tilde(mu)(S) := p_S$ for $1 <= |S| <= t$, $tilde(mu)(emptyset) := 1 - sum_(1 <= |T| <= t) p_T >= 0$, and $tilde(mu)(S) := 0$ for $|S| > t$. Since $tilde(mu)(emptyset) log_2 (1 / tilde(mu)(emptyset)) >= 0$, we have
$ sum_(1 <= |S| <= t) p_S log_2 (1 / p_S) <= H(tilde(mu)). $
Identifying $S ~ tilde(mu)$ with its indicator vector $(X_1, dots, X_n) in {0, 1}^n$, the $i$-th marginal is $q_i^((t)) := Pr_(tilde(mu))[i in S] = sum_(|S| <= t, i in S) p_S in [0, I_i (f)] subset.eq [0, 1]$. By subadditivity of Shannon entropy, $H(tilde(mu)) <= sum_(i=1)^n h_2 (q_i^((t)))$, where $h_2 (q) := q log_2 (1\/q) + (1 - q) log_2 (1 / (1 - q))$. For all $q in [0, 1]$, $(1 - q) ln(1 / (1 - q)) = (1 - q) ln(1 + q / (1 - q)) <= q$, hence
$ h_2 (q) <= psi(q) := q log_2 (e / q). $
Because $psi'(q) = (1 / (ln 2)) ln(1\/q) >= 0$ on $(0, 1]$, the function $psi$ is non-decreasing on $[0, 1]$.

*Step 3 (Hypercontractive bound on $q_i^((t))$).* For each coordinate $i in [n]$, consider the $i$-th discrete derivative $g_i (x) := x_i (f(x) - f(x^(xor i))) / 2 = sum_(S in.rev i) fhat(S) chi_(S without {i})(x)$. Since $f$ takes values in ${-1, 1}$, we have $g_i (x) in {-1, 0, 1}$ with $Pr[g_i (x) != 0] = I_i (f)$. Fix $delta in (0, 1)$ and set $q := 1 + delta in (1, 2)$, $rho := sqrt(delta)$, and $alpha := (1 - delta) / (1 + delta) in (0, 1)$, so $2\/q = 1 + alpha$. By the Bonami–Beckner hypercontractive inequality $||T_rho g_i||_2 <= ||g_i||_q$ (as in Friedgut \[2\]),
$ q_i^((t)) = sum_(|T| <= t - 1) hat(g)_i (T)^2 <= delta^(-(t-1)) sum_T delta^(|T|) hat(g)_i (T)^2 = delta^(-(t-1)) ||T_(sqrt(delta)) g_i||_2^2 <= delta^(-(t-1)) ||g_i||_q^2 = delta^(-(t-1)) I_i (f)^(1 + alpha). $
We also have the trivial bound $q_i^((t)) <= I_i (f) <= 1$.

*Step 4 (Heavy/light coordinate split).* Set $tau := delta^((t-1)\/alpha) in (0, 1]$, so $delta^(-(t-1)) tau^alpha = 1$. If $I_i (f) = 0$, then $q_i^((t)) = 0$ and $h_2 (q_i^((t))) = 0$. Otherwise:
- *Heavy coordinate ($I_i (f) >= tau$):* Since $q_i^((t)) <= I_i (f) <= 1$ and $psi$ is non-decreasing on $[0, 1]$,
  $ h_2 (q_i^((t))) <= psi(I_i (f)) = I_i (f) log_2 (e / (I_i (f))) <= I_i (f) log_2 (e / tau). $
- *Light coordinate ($0 < I_i (f) < tau$):* Write $I_i (f) = lambda tau$ with $lambda in (0, 1)$. Then $q_i^((t)) <= delta^(-(t-1)) (lambda tau)^(1 + alpha) = lambda^(1 + alpha) tau < tau <= 1$. By monotonicity of $psi$ on $[0, 1]$,
  $ h_2 (q_i^((t))) <= psi(lambda^(1 + alpha) tau) = lambda^(1 + alpha) tau (log_2 (e / tau) + (1 + alpha) log_2 (1 / lambda)) = I_i (f) (lambda^alpha log_2 (e / tau) + (1 + alpha) lambda^alpha log_2 (1 / lambda)). $
  Since $lambda in (0, 1)$ and $tau <= 1$, we have $lambda^alpha log_2 (e / tau) <= log_2 (e / tau)$. Maximizing $lambda |-> lambda^alpha ln(1\/lambda)$ over $(0, 1]$ (attained at $lambda = e^(-1\/alpha)$) gives $lambda^alpha log_2 (1\/lambda) <= 1 / (alpha e ln 2)$. Thus
  $ h_2 (q_i^((t))) <= I_i (f) (log_2 (e / tau) + (1 + alpha) / (alpha e ln 2)). $

This upper bound holds for every $i in [n]$. Summing over $i in [n]$, substituting $log_2 (e / tau) = 1 / (ln 2) + ((t - 1) / alpha) log_2 (1 / delta)$, $1\/alpha = (1 + delta) / (1 - delta)$, and $(1 + alpha) / alpha = 2 / (1 - delta)$, and adding the empty-set bound $I(f) / (ln 2)$ from Step 1 gives
$ sum_(|S| <= t) p_S log_2 (1 / p_S) <= (c(delta)(t - 1) + c_0(delta)) I(f), $
completing the proof. At $delta = 1\/2$, $c(1\/2) = 3$ and $c_0(1\/2) = (2 + 4\/e) / (ln 2) = 5.008341... < 5.00835$. #h(1fr) $square$

= Proof of Theorem 2: Size-biased hypercontractive MGF and Gibbs measure

*Proof of Theorem 2.* Let $f : {-1, 1}^n -> {-1, 1}$ be nonconstant, so $I := I(f) > 0$, and set $p_S := fhat(S)^2$, $M := M(f) >= 0$, and $M' := M ln 2 = max_(p_S > 0) ln(1 / p_S) >= 0$. If $M = 0$, then $f$ is a parity $plus.minus chi_S$ ($|S| >= 1$), so $H(fhat^2) = 0$ and part 1 holds trivially. Assume henceforth that $M > 0$.

For every coordinate $i in [n]$ with $I_i := I_i (f) > 0$, define $w_i := ln(1 / I_i) >= 0$. Whenever $p_S > 0$, every $i in S$ satisfies $I_i >= p_S > 0$, so $w_i$ is well-defined for all $i in S$.

== Step 1: Hypercontractive MGF under the size-biased law

Fix any $h in (0, 1)$, and set
$ delta := (1 - h) / (1 + h) in (0, 1), quad a := ln (1 / delta) = ln ((1 + h) / (1 - h)) = 2 atanh(h) > 0, quad c := a / h = (2 atanh(h)) / h > 2. $
Then $h = (1 - delta) / (1 + delta)$, so $2 / (1 + delta) = 1 + h$. Applying Bonami–Beckner hypercontractivity $||T_(sqrt(delta)) g_i||_2^2 <= ||g_i||_(1 + delta)^2 = I_i^(1 + h)$ to each coordinate $i$ with $I_i > 0$ and multiplying both sides by $I_i^(-h) = exp(h w_i)$ yields
$ sum_(S in.rev i) p_S exp(h w_i - a(|S| - 1)) = I_i^(-h) sum_(S in.rev i) delta^(|S| - 1) p_S <= I_i^(-h) I_i^(1 + h) = I_i. $

Define the *size-biased spectral probability law* $nu$ on nonempty subsets $S subset.eq [n]$ by $nu(S) := (|S| p_S) / I$ (so $sum_(S != emptyset) nu(S) = 1$). On the support ${S != emptyset : p_S > 0}$, set
$ Z(S) := 1 / (|S|) sum_(i in S) w_i >= 0, quad u(S) := h Z(S) - a(|S| - 1). $
By convexity of $exp$ applied to the uniform average over $i in S$,
$ exp(u(S)) = exp(1 / (|S|) sum_(i in S) (h w_i - a(|S| - 1))) <= 1 / (|S|) sum_(i in S) exp(h w_i - a(|S| - 1)). $
Taking the expectation under $S ~ nu$ and interchanging sums gives
$ EE_(S ~ nu)[exp(u(S))] <= 1 / I sum_(S != emptyset) p_S sum_(i in S) exp(h w_i - a(|S| - 1)) = 1 / I sum_(i : I_i > 0) sum_(S in.rev i) p_S exp(h w_i - a(|S| - 1)) <= 1 / I sum_(i : I_i > 0) I_i = 1. $

== Step 2: Exact pointwise concave envelope

Define $F : RR -> (0, infinity)$ by
$ F(x) := (x + sqrt(x^2 + 4 c M')) / 2. $
For every $x in RR$, $sqrt(x^2 + 4 c M') > |x|$, so $F(x) > 0$ and $F(x)(F(x) - x) = c M'$. We claim that for every integer $k >= 1$ and every real $z in RR$, setting $x := z - c k$,
$ min(M' / k, z) <= F(z - c k). $
Indeed: if $z <= F(x)$, then $min(M'\/k, z) <= z <= F(x)$; if $z > F(x)$, then $c k = z - x > F(x) - x = c M' / F(x)$, whence $k > M' / F(x)$ and therefore $min(M'\/k, z) <= M'\/k < F(x)$.

Since $u(S)\/h - c = Z(S) - (a\/h)(|S| - 1) - c = Z(S) - c |S|$, we obtain the pointwise bound
$ min(M' / (|S|), Z(S)) <= F(u(S) / h - c) $
for every nonempty $S$ with $p_S > 0$.

== Step 3: Exact concavity condition

Consider $g(v) := F((ln v) / h - c)$ for $v > 0$. Writing $x = (ln v) / h - c$ and $R := sqrt(x^2 + 4 c M')$, we have $F'(x) = (1 + x\/R) / 2 > 0$, $F''(x) = 2 c M' / R^3 > 0$, and
$ g'(v) = (F'(x)) / (h v) > 0, quad g''(v) = (F''(x) - h F'(x)) / (h^2 v^2). $
Thus $g$ is strictly increasing on $(0, infinity)$, and it is concave on $(0, infinity)$ if and only if $sup_(x in RR) F''(x) \/ F'(x) <= h$. Using $4 c M' = R^2 - x^2 = (R - x)(R + x)$ and setting $t := x\/R in (-1, 1)$ (so $1 - t^2 = 4 c M' / R^2$ and $1\/R = sqrt(1 - t^2) / (2 sqrt(c M'))$), we compute
$ (F''(x)) / (F'(x)) = (4 c M') / (R^2 (R + x)) = (R - x) / R^2 = (1 - t) / R = ((1 - t) sqrt(1 - t^2)) / (2 sqrt(c M')). $
The function $phi(t) := (1 - t) sqrt(1 - t^2) = (1 - t)^(3\/2) (1 + t)^(1\/2)$ on $(-1, 1)$ satisfies $(ln phi)'(t) = -(1 + 2 t) / (1 - t^2)$, so it attains its unique maximum at $t = -1\/2$, where $phi(-1\/2) = (3\/2)(sqrt(3)\/2) = 3 sqrt(3) / 4$. Hence
$ sup_(x in RR) (F''(x)) / (F'(x)) = kappa / sqrt(c M'), quad "where" quad kappa := (3 sqrt(3)) / 8 = 0.649519... $
Consequently, $g$ is concave on $(0, infinity)$ whenever $h sqrt(c M') >= kappa$. Setting
$ T := EE_(S ~ p)[min(M', sum_(i in S) w_i)] = sum_(S != emptyset) p_S |S| min(M' / (|S|), Z(S)) = I dot EE_(S ~ nu)[min(M' / (|S|), Z(S))] $
(the $S = emptyset$ term is $min(M', 0) = 0$), Jensen's inequality and monotonicity of $g$ together with Step 1 yield
$ T <= I dot EE_(S ~ nu)[g(exp(u(S)))] <= I dot g(EE_(S ~ nu)[exp(u(S))]) <= I dot g(1) = I dot F(-c). $

== Step 4: Truncated Gibbs reference measure and closed-form bounds

Set $q_S := product_(i in S) I_i$ for $S subset.eq [n]$ (with $q_emptyset := 1$), let $A := {S subset.eq [n] : p_S > 0 "and" sum_(i in S) w_i >= M'}$ (note $emptyset in.not A$ since $M' > 0$), and define nonnegative weights $q'_S$ on $2^([n])$ by
$ q'_S := cases(q_S & "if" S in.not A, p_S & "if" S in A.) $
Whenever $p_S > 0$, we have $q'_S > 0$. Moreover, letting $Z_(q') := sum_(S subset.eq [n]) q'_S$ and $p(A) := sum_(S in A) p_S$,
$ Z_(q') = sum_(S in.not A) q_S + sum_(S in A) p_S <= sum_(S subset.eq [n]) q_S + p(A) = product_(i=1)^n (1 + I_i) + p(A) <= e^I + p(A), $
whence $ln Z_(q') <= ln(e^I + p(A)) = I + ln(1 + e^(-I) p(A)) <= I + p(A)$. By Gibbs' inequality ($D_("KL")(p || q'\/Z_(q')) >= 0$),
$ H_("nats")(fhat^2) <= sum_(S : p_S > 0) p_S ln(1 / q'_S) + ln Z_(q'). $
On $S = emptyset$, $ln(1 / q'_emptyset) = 0 = min(M', 0)$; on nonempty $S in.not A$ with $p_S > 0$, $ln(1 / q'_S) = sum_(i in S) w_i = min(M', sum_(i in S) w_i)$; and on $S in A$, $ln(1 / q'_S) = ln(1 / p_S) <= M' = min(M', sum_(i in S) w_i)$. Hence $sum_(p_S > 0) p_S ln(1 / q'_S) <= T$. Furthermore, by Markov's inequality on the nonnegative random variable $min(M', sum_(i in S) w_i)$, $p(A) <= T \/ M'$. Combining these bounds gives, for every $h in (0, 1)$ with $h sqrt(c M') >= kappa$,
$ H_("nats")(fhat^2) <= T + I + p(A) <= (1 + 1 / M') T + I <= (1 + (1 + 1 / M') F(-c)) I. $

We now split at $M' = 2$ (i.e., $M = 2 \/ ln 2 = 2.88539...$) to obtain both closed-form bounds:
- *Regime $0 < M' <= 2$:* By the elementary bound, $H_("nats")(fhat^2) = p_emptyset ln(1 / p_emptyset) + sum_(S != emptyset) p_S ln(1 / p_S) <= Var(f) + M' Var(f) <= (M' + 1) I$. Since $0 < M' <= 2$ implies $M' <= sqrt(2 M')$ and $1 <= sqrt(2) \/ sqrt(M') < 1.8446 \/ sqrt(M')$, we immediately obtain $H_("nats")(fhat^2) <= (sqrt(2 M') + 1) I$ and $H_("nats")(fhat^2) <= (sqrt(2 M') + 1.8446 \/ sqrt(M')) I$.
- *Regime $M' >= 2$:* Choose $h := kappa \/ sqrt(2 M')$. Since $c > 2$, we have $h sqrt(c M') > h sqrt(2 M') = kappa$ (so concavity holds) and $h^2 = 27 \/ (128 M') <= 27 \/ 256 < 0.1055$, whence $1 - h^2 > 0.8945$. Using $c = 2 sum_(m=0)^infinity h^(2 m) \/ (2 m + 1) <= 2 + 2 h^2 \/ (3 (1 - h^2))$, we obtain
  $ eta := c - 2 <= (2 h^2) / (3 (1 - h^2)) <= 0.1573 / M', quad c <= 2.0787. $
  Applying $sqrt(1 + u) <= 1 + u\/2$ ($u >= 0$) twice and dropping $-eta\/2 <= 0$ yields
  $ F(-c) = (sqrt(4 c M' + c^2) - c) / 2 <= sqrt(c M') - c / 2 + c^(3\/2) / (8 sqrt(M')) <= sqrt(2 M') - 1 + A / sqrt(M'), $
  where $A := 0.1573 \/ (2 sqrt(2)) + 2.0787^(3\/2) \/ 8 = 0.4302... < 0.4303$. Substituting into $1 + (1 + 1\/M') F(-c)$ cancels the $+1$ and $-1$ terms identically:
  $ H_("nats")(fhat^2) <= (sqrt(2 M') + (sqrt(2) + A) / sqrt(M') - 1 / M' + A / (M')^(3\/2)) I. $
  Writing $x := 1 \/ sqrt(M') in (0, 1 \/ sqrt(2)]$ and $psi(x) := (sqrt(2) + A) x - x^2 + A x^3$:
  1. Since $psi'(x) = (sqrt(2) + A) - 2 x + 3 A x^2$ has discriminant $4 - 12 A (sqrt(2) + A) < -5.5 < 0$, $psi$ is strictly increasing on $(0, 1 \/ sqrt(2)]$, so $psi(x) <= psi(1 \/ sqrt(2)) = 1\/2 + 3 A \/ (2 sqrt(2)) < 0.9565 < 1$. Thus $H_("nats")(fhat^2) <= (sqrt(2 M') + 1) I$.
  2. Since $A x <= A \/ sqrt(2) < 1$, we have $-x^2 + A x^3 = -x^2(1 - A x) < 0$, so $psi(x) <= (sqrt(2) + A) x < 1.8446 \/ sqrt(M')$.

Dividing both nats bounds by $ln 2$ (noting $1.8446 \/ (ln 2)^(3\/2) = 3.1964... < 3.20$) proves part 1 for all $M >= 0$ and part 2 for all $M > 0$. Notice that the entire proof uses $M'$ only as an upper cap $ln(1 / p_S) <= M'$ on nonzero Fourier weights (in Step 4 and in the regime $0 < M' <= 2$), so both parts hold verbatim for any upper bound $M >= M(f)$. #h(1fr) $square$

*Remark 3.1 (Comparison with threshold splitting via Theorem 1).* Splitting $H(fhat^2)$ directly at degree $t >= 1$ using Theorem 1 (at $delta = 1\/2$) and Markov's inequality $sum_(|S| > t) p_S <= I(f)\/t$ gives $H(fhat^2) <= (2 sqrt(3 M(f)) + 2.0084) I(f) approx (3.4641 sqrt(M(f)) + 2.0084) I(f)$, and optimizing $delta = 1 - M(f)^(-1\/6)$ improves this only to $(sqrt(8 \/ (ln 2) M(f)) + O(M(f)^(1\/6))) I(f) approx (3.3973 sqrt(M(f)) + O(M(f)^(1\/6))) I(f)$. The size-biased MGF and Gibbs proof of Theorem 2 sharpens the leading constant by exactly $2 times$ (from $sqrt(8 \/ ln 2)$ to $sqrt(2 \/ ln 2)$) and eliminates the additive constant asymptotically.

= Corollaries, granularity bounds, and regime comparisons

*Proof of Corollary 2.1.* Since Theorem 2 holds for any upper cap $M >= M(f)$ (and $M(f) <= 2 g(f)$), setting $M := 2 g$, $M := 2(D_xor - 1)$, and $M := 2(ceil(log_2 s) - 1)$ directly in Theorem 2(1) (and in Theorem 2(2) whenever $M > 0$, without invoking monotonicity of $M |-> sqrt(2 M \/ ln 2) + 3.20 \/ sqrt(M)$) yields all three bounds with $sqrt(2 \/ (ln 2) dot 2 g) = (2 \/ sqrt(ln 2)) sqrt(g)$ and $3.20 \/ sqrt(2) = 2.2627... < 2.27$. Parts 2 and 3 use:
- *Parity decision tree depth $D_xor >= 1$ implies $g(f) <= D_xor - 1$:* Each nonempty leaf $ell$ of a depth-$D_xor$ parity decision tree (ignoring unreachable empty leaves) corresponds to an affine subspace $A_ell subset.eq FF_2^n$ of codimension $k_ell <= D_xor$, whose indicator $ind_(A_ell)$ has Fourier coefficients in $2^(-k_ell) ZZ subset.eq 2^(-D_xor) ZZ$. Writing $f = 1 - 2 sum_(ell : f(ell) = -1) ind_(A_ell)$ shows $fhat(S) in 2^(-(D_xor - 1)) ZZ$ for all $S subset.eq [n]$.
- *Fourier $s$-sparsity ($s >= 2$) implies $g(f) <= ceil(log_2 s) - 1$:* This is the granularity theorem of Gopalan, O'Donnell, Servedio, Shpilka, and Wimmer \[13\] (for $s = 1$, $f$ is a parity, so $g(f) = 0$ and $H(fhat^2) = 0$). #h(1fr) $square$

== Quantitative crossovers and regime comparisons

1. *Classes with unbounded real degree (contrast with Shmalo \[12\]):* For Boolean functions of bounded real degree $d$ (and hence ordinary decision trees of depth $D >= d$), Shmalo \[12\] already proved the stronger logarithmic bound $H(fhat^2) <= (2 log_2 (d \/ ln d) + 2 + 2 \/ (e ln 2)) I(f)$. By contrast, granularity $g$, parity decision tree depth $D_xor$, and Fourier sparsity $s$ do *not* bound real degree (e.g., parities have $g = 0$, $D_xor = 1$, $s = 1$ with $deg_RR = n$, and low-depth parity trees can have $deg_RR = Omega(n)$). On these classes, Corollary 2.1 quadratically improves the elementary / Li–Han influence-scaled bound $(2 g + 1 \/ ln 2) I(f)$ to $((2 \/ sqrt(ln 2)) sqrt(g) + 1 \/ ln 2) I(f)$ unconditionally for *every* $g >= 2$ (and $D_xor >= 3$, $s >= 5$).
2. *Comparison against dimension-dependent $O(I(f) log_2 n)$:* Conditioning the Fourier spectrum on nonempty sets (mass $V = Var(f)$) and encoding $|S|$ in unary followed by the $|S|$ indices in $[n]$ gives $H(fhat^2) <= I(f) log_2 n + O(I(f)) + h_2 (V)$, and hypercube edge-isoperimetry ($V = 4 p(1 - p)$ where $p$ is minority mass, $I(f) >= 2 p log_2 (1\/p)$) gives $h_2 (V) = O(I(f))$, yielding $H(fhat^2) <= I(f) log_2 n + O(I(f))$ even at exponentially small $I(f)$ (whereas Jensen alone gives $I(f) log_2 (e n \/ I(f))$). Because Theorem 2 is completely dimension-free, it outperforms $I(f) log_2 n + O(I(f))$ whenever $sqrt((2 \/ ln 2) M(f)) < log_2 n$, i.e., $M(f) lt.tilde ((ln 2) \/ 2) (log_2 n)^2 approx 0.3466 (log_2 n)^2$—for instance, for granularity or parity decision tree depth $o(log^2 n)$, or Fourier sparsity $2^(o(log^2 n))$—whereas $I(f) log_2 n + O(I(f))$ asymptotically dominates once $M(f) = omega(log^2 n)$ (at $M(f) = Theta(log^2 n)$, which bound is smaller depends on the leading constant).
3. *Comparison against non-influence-scaled bounds:* Arunachalam et al. \[8\] proved $H(fhat^2) <= 2 aUC^xor (f) <= 2 D_xor (f)$, Paraashar and Saurabh \[11\] proved $H(fhat^2) = O(R^xor (f))$, and $s$-sparsity gives $H(fhat^2) <= log_2 s$. Those bounds do not scale with $I(f)$, so they beat Corollary 2.1 in the high-influence regime $I(f) >> sqrt(D_xor)$ (resp. $I(f) >> sqrt(log_2 s)$). Conversely, Corollary 2.1 strictly beats the explicit $2 D_xor (f)$ bound (resp. $log_2 s$) in the low-influence regime $I(f) << sqrt(D_xor)$ (resp. $I(f) << sqrt(log_2 s)$), as illustrated by $op("AND")_k$ where $D_xor = k$ and $s = 2^k$ while $I(f) = k 2^(-(k-1))$ is exponentially small (note that $2 aUC^xor (f)$ and $O(R^xor (f))$ can themselves be much smaller than $2 D_xor (f)$).

= Proof of Theorem 3: High-degree influence refinement of Li–Han

*Proof of Theorem 3.* Split $H(fhat^2) = sum_(|S| <= t) p_S log_2 (1 / p_S) + sum_(|S| > t) p_S log_2 (1 / p_S)$. The low-degree sum $|S| <= t$ is bounded by $(3(t - 1) + 5.00835) I(f)$ via Theorem 1 at $delta = 1\/2$. For the high-degree tail $calC := {S subset.eq [n] : |S| > t}$, define a probability distribution $tilde(mu)_calC$ on $2^([n])$ by $tilde(mu)_calC (S) := p_S$ for $S in calC$, $tilde(mu)_calC (emptyset) := 1 - sum_(S in calC) p_S >= 0$, and $tilde(mu)_calC (S) := 0$ otherwise. Its $i$-th marginal is $r_i^((t)) = sum_(|S| > t, i in S) p_S in [0, I_i (f)] subset.eq [0, 1]$, with $sum_(i=1)^n r_i^((t)) = I_(> t)(f)$. By subadditivity of Shannon entropy and $h_2 (q) <= q log_2 (e\/q)$,
$ sum_(S in calC) p_S log_2 (1 / p_S) <= H(tilde(mu)_calC) <= sum_(i=1)^n h_2 (r_i^((t))) <= sum_(i=1)^n r_i^((t)) log_2 (e / r_i^((t))). $
Adding Theorem 1 gives the first inequality. Because $x |-> x log_2 (e\/x)$ is concave on $[0, infinity)$ (with $0 log_2 (e\/0) := 0$), Jensen's inequality gives
$ sum_(i=1)^n r_i^((t)) log_2 (e / r_i^((t))) <= I_(> t)(f) log_2 ((e n) / (I_(> t)(f))), $
and rewriting $3(t - 1) + 5.00835 = 3 t + 2.00835$ gives the second inequality. #h(1fr) $square$

= Exhaustive computational verification

All analytic lemmas and main inequalities were independently verified in Python (`verify_fei.py`):
- *Analytic lemmas:* The pointwise envelope $min(M'\/k, z) <= F(z - c k)$, the exact concavity supremum $sup_(x in RR) F''(x) \/ F'(x) = (3 sqrt(3) \/ 8) \/ sqrt(c M')$ (error $< 1.2 times 10^(-8)$), and both Theorem 2 bounds across $M in (0, 10^4]$ passed with positive margin everywhere.
- *Exhaustive $n = 4$ verification:* Over all $65,534$ nonconstant $4$-variable Boolean functions, Theorem 1 ($t = 1, 2, 3, 4$), Theorem 2 (universal and zero-constant asymptotic bounds), Theorem 3 ($t = 1, 2, 3$), the size-biased MGF inequality $EE_(S ~ nu)[exp(u(S))] <= 1$ (at $h = 1\/3$, max observed $1.000000$), and the GOSSW granularity bound $g <= ceil(log_2 s) - 1$ ($s >= 2$) all held with zero violations. Maximum observed ratios $H_(<= t) \/ I(f)$ were $1.6226, 2.6226, 3.2150, 3.4025$ against Theorem 1 bounds $5.0083, 8.0083, 11.0083, 14.0083$; the maximum ratio $H(fhat^2) \/ ((sqrt(2 \/ (ln 2) M) + 1 \/ ln 2) I)$ was $0.6107$.
- *Structured families:* Table 2 reports exact Fast Walsh–Hadamard Transform evaluations across $op("AND")_k$, $op("MAJ")_k$, $op("MUX")_k$, and $op("Tribes")(4 times 3)$, confirming zero violations and showing that Theorem 2 strictly beats the elementary bound $(M(f) + 1 \/ ln 2) I(f)$ across every tested family (by up to $2.7 times$ already at $n = 12$).

#block(breakable: false)[
#align(center)[
#set text(size: 8.2pt)
#set par(justify: false)
#table(
  columns: (1.05in, 0.65in, 0.72in, 0.62in, 0.85in, 0.85in, 0.85in, 0.78in),
  align: (left, right, right, right, right, right, right, right),
  stroke: 0.4pt,
  inset: 3.3pt,
  [*Family*], [$I(f)$], [$H(fhat^2)$], [$M(f)$], [*Thm 2 (univ.)*], [*Thm 2 (asym.)*], [*Elementary*], [$EE_nu [e^(u(S))]$],
  [$op("AND")_4$], [$0.5000$], [$1.7012$], [$6.00$], [$2.8018$], [$2.7336$], [$3.7213$], [$0.843750$],
  [$op("AND")_8$], [$0.0625$], [$0.2402$], [$14.00$], [$0.4874$], [$0.4507$], [$0.9652$], [$0.672717$],
  [$op("AND")_12$], [$0.0059$], [$0.0229$], [$22.00$], [$0.0551$], [$0.0507$], [$0.1374$], [$0.536353$],
  [$op("MAJ")_5$], [$1.8750$], [$3.3254$], [$6.00$], [$10.5066$], [$10.2510$], [$13.9551$], [$0.639192$],
  [$op("MAJ")_9$], [$2.4609$], [$5.2602$], [$10.83$], [$17.3072$], [$16.1498$], [$30.2025$], [$0.500412$],
  [$op("MAJ")_13$], [$2.9326$], [$6.7520$], [$15.36$], [$23.7517$], [$21.9156$], [$49.2646$], [$0.435087$],
  [$op("MUX")_2$ ($n = 6$)], [$2.0000$], [$4.0000$], [$4.00$], [$9.6800$], [$9.9946$], [$10.8854$], [$0.679553$],
  [$op("MUX")_3$ ($n = 11$)], [$2.5000$], [$6.0000$], [$6.00$], [$14.0088$], [$13.6680$], [$18.6067$], [$0.538811$],
  [$op("Tribes")(4 times 3)$], [$2.0098$], [$6.2880$], [$22.00$], [$18.9120$], [$17.3836$], [$47.1143$], [$0.787939$],
)
#v(0.15em)
#text(size: 8.0pt)[*Table 2:* Exact spectral entropy, Theorem 2 universal and zero-constant asymptotic bounds, elementary bound $(M(f) + 1\/ln 2) I(f)$, and size-biased MGF (at $h = 1\/3$) on structured Boolean function families.]
]
]

= References

#set text(size: 8.9pt)
#set par(leading: 0.42em)

\[1\] E. Friedgut and G. Kalai. _Every monotone graph property has a sharp threshold._ Proceedings of the American Mathematical Society 124(10), 1996, pp. 2993–3002. \
\[2\] E. Friedgut. _Boolean functions with low average sensitivity depend on few coordinates._ Combinatorica 18(1), 1998, pp. 27–35. \
\[3\] R. O'Donnell, J. Wright, and Y. Zhou. _The Fourier entropy–influence conjecture for certain classes of Boolean functions._ Proceedings of ICALP 2011, LNCS 6755, pp. 330–341. \
\[4\] N. Keller, E. Mossel, and T. Schlank. _A note on the entropy/influence conjecture._ Discrete Mathematics 312(22), 2012, pp. 3364–3372 (`arXiv:1105.2651`). \
\[5\] A. Wan, J. Wright, and C. Wu. _Decision trees, protocols, and the Fourier entropy–influence conjecture._ Proceedings of ITCS 2014, pp. 67–80 (`arXiv:1312.3003`). \
\[6\] S. Chakraborty, R. Kulkarni, S. V. Lokam, and N. Saurabh. _Upper bounds on Fourier entropy._ Theoretical Computer Science 654, 2016, pp. 92–112. \
\[7\] G. Shalev. _On the Fourier entropy influence conjecture for extremal classes._ Preprint, 2018 (`arXiv:1806.03646`). \
\[8\] S. Arunachalam, S. Chakraborty, M. Koucký, N. Saurabh, and R. de Wolf. _Improved bounds on Fourier entropy and min-entropy._ ACM Transactions on Computation Theory 13(4), 2021, Article 24 (`arXiv:1809.09819`). \
\[9\] X. Han. _A new bound for the Fourier–Entropy–Influence conjecture._ Preprint, 2023 (`arXiv:2312.08271`). \
\[10\] P. Li and G. Han. _Strengthening Han's Fourier entropy–influence inequality via an information-theoretic proof._ Preprint, December 2025 (`arXiv:2512.03117`). \
\[11\] M. Paraashar and N. Saurabh. _Fourier entropy bounds via approximations._ Preprint, November 2026 (`arXiv:2611.06451`). \
\[12\] Y. Shmalo. _Fourier entropy–influence constants for bounded-degree Boolean functions._ Zenodo preprint, 23 November 2026 (`https://zenodo.org/records/24453740`, `fei-bounded-degree-constants.pdf`). \
\[13\] P. Gopalan, R. O'Donnell, R. A. Servedio, A. Shpilka, and K. Wimmer. _Testing Fourier dimensionality and sparsity._ SIAM Journal on Computing 40(4), 2011, pp. 1075–1100.
