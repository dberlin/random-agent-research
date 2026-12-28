# Unconditional NEXP and NQP Lower Bounds Against Weighted $\mathsf{EPTF}_d \circ \mathsf{ACC}^0 \circ \mathsf{THR}$ Circuits

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_weighted_eptf.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and self-contained computational verification suite (`verify_weighted_eptf.py`) establishing unconditional $\mathsf{NEXP}$ and $\mathsf{NQP}$ circuit lower bounds against weighted exact polynomial threshold gates ($\mathsf{EPTF}_{d, W}$ and $\mathsf{NEPTF}_{d, W}$) on top of $\mathsf{ACC}^0_h[m] \circ \mathsf{THR}$ circuits (with arbitrary real weights in the bottom $\mathsf{THR}$ layer), strictly generalizing Vyas–Williams (STACS 2020 / ToCS 2023, `arXiv:2001.07788`).

### Main Results

1. **Theorem 1 ($\mathsf{NEXP}$ Lower Bound):** For every constant depth $h \ge 1$, modulus $m \ge 2$, and degree $d \ge 1$, there exists $\beta = \beta(h, m, d) > 0$ (specifically $\beta = \varepsilon/3$, with expander walk length $k(n) = \lceil n^{2\varepsilon/3} \rceil$ fixed up front) such that
   $$\mathsf{NEXP} \not\subseteq \mathsf{EPTF}_{d, 2^{n^\beta}} \circ \mathsf{ACC}^0_h[m] \circ \mathsf{THR} \qquad \text{and} \qquad \mathsf{NEXP} \not\subseteq \mathsf{NEPTF}_{d, 2^{n^\beta}} \circ \mathsf{ACC}^0_h[m] \circ \mathsf{THR}$$
   for polynomial-size circuits, using Lemma 4 and the Impagliazzo–Kabanets–Wigderson (2002) collapse $\mathsf{NEXP} \subseteq \mathsf{P/poly} \implies \mathsf{P}^{\mathsf{NEXP}} = \mathsf{NEXP}$ to decouple $N_{\mathrm{eval}} = O(n)$ from the witness-circuit exponent $c_w$.
2. **Theorem 2 ($\mathsf{NQP}$ Lower Bound):** For every constant $h \ge 1, m \ge 2, d \ge 1$ and every constant $a \ge 1$ (fixing $k(n) = \lceil (\log n)^{a+1} \rceil$ and $c = \lceil 2(a+2)/\varepsilon \rceil$ up front),
   $$\mathsf{NQP} \not\subseteq \mathsf{EPTF}_{d, 2^{(\log n)^a}} \circ \mathsf{ACC}^0_h[m] \circ \mathsf{THR} \qquad \text{and} \qquad \mathsf{NQP} \not\subseteq \mathsf{NEPTF}_{d, 2^{(\log n)^a}} \circ \mathsf{ACC}^0_h[m] \circ \mathsf{THR}$$
   for polynomial-size circuits, using Lemma 4, the Murray–Williams (STOC 2018) Easy Witness Lemma for $\mathsf{NQP}$, and $L_{\mathrm{eval}}, \overline{L_{\mathrm{eval}}} \in \mathsf{P} = \mathsf{coP} \subseteq \mathsf{NQP}$ (no $\mathsf{NQP} = \mathsf{coNQP}$ collapse needed).
3. **Corollary 3 (Constant-Fanin Boolean & $O(1)$-Sparse Extensions):** Subsumes $\mathsf{OR}_r \circ \mathsf{EPTF}_{d, W} \subseteq \mathsf{EPTF}_{rd, 2^{r^2 d} W^r}$, $\mathsf{AND}_r \circ \mathsf{EPTF}_{d, W} \subseteq \mathsf{EPTF}_{2d, r 2^{4d} W^2}$ (and De Morgan duals for $\mathsf{NEPTF}_{d, W}$), and $k$-sparse degree-$d$ PTF gates $\mathbb{I}[P(y) \in \{t_1, \dots, t_k\}] \subseteq \mathsf{EPTF}_{kd, 2^{k^2 d}(2W)^k}$ on top of $\mathsf{ACC}^0_h[m] \circ \mathsf{THR}$.
4. **Lemma 4 (Exact Integerization):** Via a Cramer–Hadamard integer basis of $U^\perp$ and hyperplane avoidance (plus a one-parameter moment-curve variant), arbitrary real weights in $\mathsf{EPTF}_d$ / $\mathsf{NEPTF}_d$ round exactly to integers of bit-length $O(M \log M + n)$, proving polynomial-size $\mathsf{EPTF}_d \circ \mathsf{ACC}^0_h[m] \circ \mathsf{THR} \subseteq \mathsf{P/poly}$.
5. **Theorem 5 (Deterministic Exact $\mathsf{TAUTOLOGY}$ with Zero Weight Cap):** Deterministic $2^{n - \Omega(n^\varepsilon)} \cdot \mathrm{poly}(B)$-time exact $\mathsf{TAUTOLOGY}$ for $\mathsf{AND}_{2^{n^\delta}} \circ \mathsf{OR}_r \circ \mathsf{EPTF}_d \circ \mathsf{ACC}^0_h[m] \circ \mathsf{THR}$ (and dual exact $\mathsf{SAT}$ for $\mathsf{OR}_{2^{n^\delta}} \circ \mathsf{AND}_r \circ \mathsf{NEPTF}_d \circ \mathsf{ACC}^0_h[m] \circ \mathsf{THR}$) with arbitrary $B$-bit integer weights, plus a mod-$p$ ($p = \mathrm{poly}(n)$) bottleneck analysis for $\mathsf{E}^{\mathsf{NP}}$.

## Reproduction

- **Compile PDF:** `python -c "import typst; typst.compile_with_warnings('Paper.typ', output='Paper.pdf')"` (0 errors, 0 warnings).
- **Run verification suite:** `python verify_weighted_eptf.py` (exits `0`).
