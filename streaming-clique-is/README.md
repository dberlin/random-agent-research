# Tight and Near-Tight Deterministic Streaming Lower Bounds for Approximate Maximum Clique and Maximum Independent Set

[PDF](Paper.pdf) · [Typst](Paper.typ) · [Verification Script](verify_streaming_clique.py)

## Overview

This directory contains the standalone manuscript (`Paper.typ`, compiled to `Paper.pdf`) and independent Python verification script (`verify_streaming_clique.py`) establishing unconditional deterministic two-party one-way communication and one-pass streaming lower bounds for $\beta$-approximate Maximum Clique and Maximum Independent Set (Max IS), sharpening the $\Omega(n^2 / (\beta \log n))$ bound of Adithya Diddapur (`arXiv:2609.18635`, September 2026; valid for $\beta \le \frac{\sqrt{n}}{36 \log n}$) toward the folklore deterministic $O(n^2 / \beta)$ upper bound.

### Main Results

1. **Theorem 1 (Strict Simple-Graph Insertion-Only Model, $E_A \cap E_B = \emptyset$):** Combining an affine-line packing over $\mathbb{F}_q^2$ ($t = q^2 > n^2 / (64 k^2)$ transversals of size $4k$ with $|I_a \cap I_b| \le 1$) with a blow-up of a Ramsey graph yields $\Omega(n^2 / (\beta \log(2\beta)))$ deterministic space lower bounds for both Max Clique and Max IS—for search ($> n^2 / (576 \beta \log_2(32\beta))$), promise gap-decision, and one-sided $\beta$-estimation ($> n^2 / (985 \beta \log_2(32\beta))$ via Kleitman's Diameter Theorem)—whenever $n \ge 32 k^2$ with $k = \lceil 8 \beta \log_2(32 \beta) \rceil$. For constant $\beta \ge 1$ this achieves tight $\Omega(n^2)$, and for all $\beta = n^{o(1)}$ it improves Diddapur's space bound by $\Theta(\log n / \log(2\beta)) = \omega(1)$ (matching the $\Theta(\sqrt{n}/\log n)$ $\beta$-range up to a constant).
2. **Theorem 2 (Exact Tight $\Omega(n^2 / \beta)$ in Edge-Union and Vertex-Deletion Models):** Dropping the Ramsey blow-up ($k = \lfloor \beta \rfloor + 1$, valid for all real $1 \le \beta < \lfloor \frac{\sqrt{n}}{4\sqrt{2}} \rfloor$, in particular all $1 \le \beta \le \frac{\sqrt{n}}{4\sqrt{2}} - 1$) yields exact tight $\Omega(n^2 / \beta)$ deterministic lower bounds (search $> n^2 / (128 \beta)$, gap-decision and one-sided $\beta$-estimation $> n^2 / (219 \beta)$) in the insertion-only **edge-union** model ($G = (V, E_A \cup E_B)$, duplicate edges permitted) for Max IS, and in the **vertex-deletion dynamic** streaming model ($G = G_A[S]$, where each `delete(v)` removes $v$ and all incident edges) for Max Clique—eliminating the $\log n$ loss in both space and $\beta$-range.
3. **Folklore Upper Bound & Task Distinctions:** The folklore deterministic $O(n^2 / \beta)$ algorithm (partition $V$ into $\lceil \beta \rceil$ parts and store the induced subgraphs) works in all three models. Both theorems explicitly separate deterministic search, promise gap-decision, one-sided $\beta$-estimation, and two-sided $\beta$-estimation (the latter replacing $\beta$ by $\beta^2$). All bounds are deterministic only; randomized algorithms achieve $\tilde{\Theta}(n^2 / \beta^2)$ (Halldórsson–Sun–Szegedy–Wang, ICALP 2012).

## Reproduction

- Run verification: `python verify_streaming_clique.py`
- Compile manuscript: `typst compile Paper.typ Paper.pdf` (or via Python `typst.compile_with_warnings("Paper.typ", output="Paper.pdf")`)
