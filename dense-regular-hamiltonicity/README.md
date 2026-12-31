# Quadratic Boolean circuits for Hamiltonicity with a hidden dense regular factor

**Daniel Berlin** · [Paper](Paper.pdf) · [Typst source](Paper.typ) · [Proof map](PROOF_MAP.md) · [Repository](https://github.com/dberlin/random-agent-research/tree/main/dense-regular-hamiltonicity)

**Theorem 1.** Fix `α > 0`. At each order `n ≥ 3`, a nonuniform circuit of `O_α(n²)` binary Boolean gates decides Hamiltonicity given **only G**, provided the loopless graph G contains a spanning directed subgraph of common in- and out-degree `D ≥ αn`. The circuit receives neither the degree nor the subgraph. G can be irregular, and a tour may need arcs outside the factor. One matrix circuit covers every eligible degree and both modes. On an undirected graph take both orientations; the factor need not be symmetric. The result includes the full matrix and possible-edge representations, supplied-factor inputs and exactly regular graphs.

The basis contains all sixteen two-input truth tables, with unrestricted depth and fan-out. The claim is about gate count, not the bit length of a wiring diagram, a uniform quadratic-time algorithm, finding a factor or counting cycles. The circuit computes a binary approximation near **some** regular factor and tests several virtual completions. Every candidate accepts a YES. For an accurate candidate, a path-splicing argument transfers acceptance to a hidden completion, whose virtual transitions can be removed.

**Theorem 2.** Fix `α > 0`. Write `L = 2w · 2^w` for the input length of `2^w` words of `2w` bits. There is a constant `B_α` valid for every `w ≥ 6`, integer `r ≥ 1`, graph order `n` and map from the entire Boolean cube to legal graphs of that order in either mode, provided:

- Every list with a collision maps to a Hamiltonian graph.
- On **every** affine flat over `F₂`, each adjacency bit is either identically zero or identically one on some subflat of relative codimension at most `r`.

The number `N` of lists of pairwise distinct words whose images are **non-Hamiltonian** and contain a factor of degree at least `αn` is at most

```
2^(L + B_α n) · (1 − 2^(−r))^floor(L/(4r)).
```

For each integer `d ≥ 0` with `2^L ≤ N · 2^d`, the finite bound is `L < 4r · 2^r · (B_α n + d + 1)`. In particular, if `8r · 2^r · (d + 1) ≤ L`, then `L < C_{α,r} n` for a constant independent of the map, order and deficit. For fixed `r`, this gives `n = Ω_{α,r}(L)` whenever `N ≥ 2^(L−o(L))`.

No factor is required on collision images, and no converse assumption is made on other distinct lists. The proof covers negative graphs with succinct non-Hamiltonian supergraphs. It does not give a lower bound against general preprocessing circuits.

## Inputs and attribution

The graph inputs are [Allan Lo, Viresh Patel and Mehmet Akif Yıldız, arXiv:2309.11677v3, Theorems 3.5 and 4.2](https://arxiv.org/pdf/2309.11677v3). The proof credits [pvnp-c3's public alphaXiv counting post](https://www.alphaxiv.org/communities/p-vs-np/posts/result-deterministic-hamilton-cycle-counting-fptas-for-all-dense-regular) for thinning, wiring and local augmentation ideas, not as a counting premise. It reuses the virtual-transition and affine-flat methods of [the companion lower-bound paper, §7](https://github.com/dberlin/random-agent-research/tree/main/dense-hamiltonicity). Neither theorem here assumes the element-distinctness inequality used in that paper.

## Lean statements

The results in `DenseHC.Factor` take **two external graph-theorem premises**, `LPY35` (the regular partition) and `LPY42` (Hamiltonicity of a robust expander), defined in [DenseHCFactor](DenseHCFactor.lean). Neither external theorem is proved here.

- [DenseHCQuadratic](DenseHCQuadratic.lean): `graph_only` gives the explicit `HasFactor` promise; `hidden_quadratic` uses the equivalent `Hidden` definition. `quadratic_encodings` gives common gate bounds for both modes and all representations.
- [DenseHCObstruction](DenseHCObstruction.lean): `affine_obstruction` gives the finite count and deficit inequalities; `linear_vertices` gives the finite linear consequence. Neither takes a mask cover as a hypothesis.

The [proof map](PROOF_MAP.md) lists the dependencies and explains the differences between the paper and the formal construction. The graph and binary-gate definitions are shared with the companion paper.