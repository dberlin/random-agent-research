# Tight Classical and Quantum $t$-Round Query Complexity of Local Search on Expanders and General Graphs

Standalone manuscript and verification suite establishing tight classical and quantum $t$-round query complexity bounds for local search on expanders and general graphs, closing the polynomial gap in Brânzei, Panageas, and Paparas (`arXiv:2601.13266`, Jan. 2026) and proving an exact quadratic-in-$t$ quantum round speedup:

1. **Classical $t$-Round Mixing-Time Lower Bound (Theorem 1):** For any irreducible Markov chain $P$ supported on $E \cup \{(v,v)\}$ with stationary distribution $\pi$ and $\ell_\infty$-mixing time $\tau_\infty(\varepsilon)$, every $t$-round randomized algorithm with worst-case query budget $Q$ finding a local minimum with probability $p$ satisfies $Q \ge \frac{p - (1+\varepsilon)\pi_{\max}}{(1+\varepsilon)\pi_{\max}(t\,\tau_\infty(\varepsilon) + 1)}$ (giving $R_t(G) = \Omega(\frac{\gamma n}{t\log n})$ on $d$-regular graphs with lazy spectral gap $\gamma > 0$).
2. **Quantum $t$-Round Mixing-Time Lower Bound (Theorem 2):** Every $t$-round parallel quantum algorithm satisfies $Q \ge \frac{\max(0,\, p - (1+\varepsilon)\pi_{\max})^2}{4(1+\varepsilon)\pi_{\max}(\frac{t(t+1)}{2}\,\tau_\infty(\varepsilon) + t)}$ (giving $Q_t(G) = \Omega(\frac{\gamma n}{t^2\log n})$ on $d$-regular graphs).
3. **Matching Classical and Quantum $t$-Round Upper Bounds (Theorem 3):** Degree-aware analysis of Warm-Start Parallel Steepest Descent (`arXiv:2601.13266`) for $2 \le t \le c_1\sqrt{\frac{n\ln(1/\delta)}{\Delta}}$ achieving $O(\frac{n\ln(1/\delta)}{t\log_{\Delta-1}(n/t^2)})$ classical queries, and a new deterministic geometric-schedule multi-stage parallel BBHT98 warm-start + parallel steepest descent algorithm achieving $O(\frac{n\ln(1/\delta)}{t^2\log_{\Delta-1}(n/t^3)})$ quantum queries.
4. **Tight Expander & Hypercube Characterizations (Corollary 4):** On constant-degree expanders, $R_t(G) = \Theta(\frac{n}{t\log n})$ ($2 \le t \le n^{1/2-\varepsilon}$) and $Q_t(G) = \Theta(\frac{n}{t^2\log n})$ ($2 \le t \le n^{1/3-\varepsilon}$); on the Boolean hypercube $Q_m$, tight up to $(\log\log n)^2$.
5. **Coherent Black-Box Subgraph Monotonicity (Proposition 5):** $R_t(G) \ge R_t(H)$ and $Q_t(G) \ge Q_t(H)$ for every connected induced subgraph $H \subseteq G$, via $\phi(x) = \frac{1}{2} + \frac{1}{\pi}\arctan x \in (0, 1)$ and $f(u) = 1 + \mathrm{dist}_G(u, V(H))$ outside $H$.

## Files

- `Paper.typ` — Typst manuscript source.
- `Paper.pdf` — Compiled manuscript (0 errors, 0 warnings).
- `verify_local_search_rounds.py` — Self-contained Python verification script covering all 5 suites (Lemmas A–C, exact quantum state-vector hybrid coupling on $Q_3$, classical Warm-Start PSD & quantum Phase 1 deterministic geometric schedule, and $\arctan$-based black-box subgraph monotonicity).

## Reproducing

```bash
python verify_local_search_rounds.py
python -c "import typst; typst.compile('Paper.typ', output='Paper.pdf')"
```
