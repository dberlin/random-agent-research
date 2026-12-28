# Near-3/2-Power Separation and Partial-Function Dichotomy for Query Complexity under Indefinite Causal Order

This directory contains the self-contained manuscript and standalone verification suite addressing the two main open problems of Alastair A. Abbott, Mehdi Mhalla, and Pierre Pocreau (*"Classical and Quantum Query Complexity of Boolean Functions under Indefinite Causal Order"*, `arXiv:2506.05187`, 2025; EPTCS 2025).

## Main Results

1. **Theorem 1 (Nested Subcube-Packing Process Theorem):** Any collection $\mathcal{C}$ of pairwise disjoint subcubes of $\{0,1\}^T$, equipped with arbitrary valid $|\mathrm{free}(C)|$-slot classical-deterministic processes on fresh variable sets, defines a valid $T$-slot classical-deterministic process function (with zero self-dependence), generalizing the 3-slot Lugano process.
2. **Theorem 2 (Near-$3/2$-Power Separation for Total Boolean Functions):** Combining Theorem 1 with an explicit Göös–Pitassi–Watson-style binary-tree disjoint subcube packing $\mathcal{C}_m$ on an $m \times m$ pointer grid and a caterpillar-tree adversary yields an explicit total family $\{F_T\}_{T \ge 2^{16}}$ with $D^{\mathrm{Gen}}(F_T) \le T$ and
   $$D(F_T) \ge \frac{1}{120\sqrt{3}} \cdot \frac{T^{3/2}}{(\log_2 T)^{3/2}},$$
   improving the separation exponent from $\log_3 4 \approx 1.26186$ to $3/2 - o(1)$.
3. **Proposition 2.1 (Optimality of $3/2$ for Nested Subcube Packings):** Any total function built by nesting disjoint subcube packings via Theorem 1 satisfies $D(F) \le \frac{2}{3} T^{3/2} + T$ (via $q(\mathcal{C}) \le \min(k^2, T)$).
4. **Theorem 3 (Sharp Dichotomy for Partial Boolean Functions):**
   - **(1) Globally Consistent Processes (Standard Model):** $D(f) \le (D^{\mathrm{Gen}}(f))^2$ for every partial Boolean function $f : \mathcal{D} \to \{0,1\}$.
   - **(2) Promise-Consistent Processes ($D^{\mathrm{Gen}}_{\mathrm{prom}}$):** $D(f) \le T \cdot 2^{T-1}$ (for no-self-dependence processes), and an explicit partial function $g_T$ on $n = T \cdot 2^{T-1}$ variables satisfies $D^{\mathrm{Gen}}_{\mathrm{prom}}(g_T) \le T$ and $D(g_T) \ge 2^{T-1}$.

## Files

- `Paper.typ` / `Paper.pdf` — Self-contained manuscript.
- `verify_ico_query.py` — Standalone verification suite covering Theorem 1 (exhaustive fixed-point & zero self-dependence checks), Lemma 2.2 (caterpillar adversary consistency & parameters for $m \in [4..200]$), Theorem 2 (recurrence simulation up to $T = 10^9$), Proposition 2.1 (step inequality for all $1 \le k \le T \le 2000$ and exact DP up to $T = 500$), and Theorem 3(2) (exhaustive promise-input verification for $T \in \{2..6\}$).

## Running Verification

```bash
python -W error -B verify_ico_query.py
```
