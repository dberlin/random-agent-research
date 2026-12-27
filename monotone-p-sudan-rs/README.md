# An $\exp\!\left(\Omega\!\left(\frac{N^{1/4}}{\sqrt{\ln N}}\right)\right)$ Monotone Circuit Lower Bound in $\mathsf{P}$ via Monotonized Sudan List-Decoding

[PDF](Paper.pdf) · [Typst](Paper.typ)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) showing that adjoining a cardinality threshold $|S_x| > M_{\max}$ places Andreev's (1985) polynomial-graph monotone function $f_{\mathrm{GS}} : \{0,1\}^N \to \{0,1\}$ into deterministic $\mathsf{P}$ (via Sudan $r = 1$ list-decoding + characteristic-$2$-safe Roth–Ruckenstein root-finding) with no loss in its $\exp\!\left(\Omega\!\left(\frac{N^{1/4}}{\sqrt{\ln N}}\right)\right)$ monotone circuit lower bound.

### Main Results

1. **Theorem 1 (Worst-Case Monotone Circuit Lower Bound in $\mathsf{P}$):** For $Q = 2^{\lfloor \frac{1}{2}\log_2 N \rfloor}$ ($Q^2 \le N < 4Q^2$), $d = 2\ell = \Theta(\sqrt{Q/\ln Q})$ (with a fixed concrete universal integer constant $C_0 > 1$ hardwired for the robust sunflower lemma), and $M_{\max} = \lfloor Q^2/(3d)\rfloor$, the function $f_{\mathrm{GS}}(x)$ accepts iff $|S_x| > M_{\max}$ or $S_x \subseteq \mathbb{F}_Q^2$ contains the graph of a degree-$\le d$ polynomial over $\mathbb{F}_Q$.
   - Without the threshold clause $|S_x| > M_{\max}$, this is Andreev's (1985) polynomial function (for which Alon–Boppana 1987 proved $\exp(\Omega(N^{1/4 - o(1)}))$ in $\mathsf{NP}$). Adjoining $|S_x| > M_{\max}$ preserves monotonicity while making the function decidable in deterministic $\mathrm{poly}(N)$ time via Sudan ($r = 1$) bivariate interpolation paired with characteristic-$2$-safe Roth–Ruckenstein root-finding using brute-force univariate root search over $\mathbb{F}_Q$.
   - The $\exp\!\left(\Omega\!\left(\frac{N^{1/4}}{\sqrt{\ln N}}\right)\right)$ monotone circuit lower bound is proved via the Razborov approximation method with the Rao / Bell–Chueluecha–Warnke / Cavalar–Kumar–Rossman robust sunflower lemma. Relative to published monotone circuit lower bounds in $\mathsf{P}$—Tardos (1988, $\exp(\Omega(N^{1/6}/(\ln N)^{1/3}))$), Garg–Göös–Kamath–Sokolov (2018/2020, $\exp(N^\varepsilon)$ for a small unspecified $\varepsilon > 0$ for lifted $\mathbb{Z}_2$-Tseitin / 3XOR-SAT in $\oplus\mathsf{L} \subseteq \mathsf{P}$), and Cavalar–Göös–Riazanov–Sofronova–Sokolov (2025/2026, $\exp(\Omega(N^{1/6 - o(1)}))$ for Bipartite Perfect Matching)—this raises the explicit exponent in $\mathsf{P}$ from $1/6$ to $1/4$.
2. **Theorem 2 (Distributional Average-Case Hardness in $\mathsf{P}$):** On the balanced mixture $\mathcal{D} = \frac{1}{2} X + \frac{1}{2} Y$ of the random polynomial-graph distribution $X$ and the $p$-biased distribution $Y \sim \mu_p$ ($p = 1/(4d)$), every monotone circuit of size $< S_0$ agrees with $f_{\mathrm{GS}}$ with probability at most $\frac{1}{2} + \frac{1}{20} + o(1)$; more generally, for every constant $\delta \in (0, 1/2]$ (and vanishing $\delta \ge 1/(8e\ell)$), every monotone circuit of size $\le \delta B^{\ell'} = \exp\!\left(\Omega\!\left(\frac{\delta \ln(1/\delta) N^{1/4}}{\sqrt{\ln N}}\right)\right)$ agrees with $f_{\mathrm{GS}}$ on $\mathcal{D}$ with probability at most $\frac{1}{2} + \delta$.
3. **Theorem 3 (Code-Based and Robust-Sunflower Sharpness Barriers):** Proves that $s$-folded Reed–Solomon codes yield exponent $s/(s+1)^2$ (uniquely maximized at $s = 1 \implies 1/4$), one-point algebraic-geometry codes in the non-special Riemann–Roch regime hit the same $O(N^{1/4}/(\ln N)^{3/4})$ barrier via the Drinfeld–Vlăduț bound, and the general robust-sunflower method caps at $\exp(O(\sqrt{N\ln N}))$ even in $\mathsf{NP}$.

## Reproduction

Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
