# Optimal $O(\log n \log(1/\varepsilon))$ INW Seed Length for Width-$3$ Regular Read-Once Branching Programs

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verifier](verify_part2_automaton.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and exhaustive machine-verification script (`verify_part2_automaton.py`) proving that the classical Impagliazzo–Nisan–Wigderson (INW) pseudorandom generator fools every width-$3$ regular read-once branching program (ROBP) of length $n$ to error $\varepsilon$ with optimal seed length
$$O\!\big(\log n \cdot \log(1/\varepsilon)\big).$$
This removes the $\log\log n$ factor in the $O(\log n \cdot (\log\log n + \log(1/\varepsilon)))$ bound of Braverman–Rao–Raz–Yehudayoff (FOCS 2010 / SICOMP 2014) for width-$3$ regular ROBPs, matches the Hoza–Pyne–Vadhan (Algorithmica 2024) spectral-analysis lower bound for INW (optimal within spectral INW analyses), and achieves this seed length via a true (non-negative) PRG without negative weights.

### Proof Structure

1. **Five Elementary Structural Lemmas (Section 3):** $30$-matrix universal spectral gap of doubly stochastic width-$3$ transition products (Lemma 1), $2$-value exact $1/2$-oscillation drop invariant (Lemma 2), exact $3/4$ survival-gap lemma for the backward partition chain $K_I$ on $S_3 / \sim$ (Lemma 3), universal $2$-step $3/4$-contraction of killing steps (Lemma 4), and a one-line conservation law (Lemma 5).
2. **Part I (Proposition 1, Section 4):** Uniform $O(\lambda)$ bound $\|F_I\|_{2 \to 2} \le 72\lambda$ on the orthogonal error component $F_I = \Pi_\perp E_I \Pi_\perp$ via a $3$-direction norm.
3. **Part II (Proposition 2, Section 5):** Uniform $O(\lambda)$ bound $\|\widetilde{K}_I - K_I\|_{\infty \to \infty} \le 2.267 \times 10^9 \lambda$ via a closed finite-state automaton in a bi-weighted $4$-direction norm, exhaustively verified across all $1{,}174$ transition inequalities with strictly outward-rounded constants by `verify_part2_automaton.py` (0 failures, minimum relative margin $0.1455\%$).
4. **Part III (Proposition 3, Section 6):** Uniform $O(\lambda)$ bound $|g_I^T e_c| \le C_g \lambda$ on the row-imbalance vector $g_I^T = \frac{1}{3}\mathbf{1}^T E_I \Pi_\perp$ via an exact INW imbalance-variance identity (Lemma 6) and a $1/2$-homogeneous Bellman super-solution on $S_3 / \sim$ (Lemma 7).

## Reproduction

- **Verify Part II automaton:**
  ```bash
  python verify_part2_automaton.py
  ```
- **Compile manuscript:**
  Compile `Paper.typ` to `Paper.pdf` with Typst (e.g., `typst compile Paper.typ Paper.pdf` or via Python `typst.compile("Paper.typ", output="Paper.pdf")`).
