# Dense Hamiltonicity requires Ω(V²(log V)^σ) Boolean gates

**Daniel Berlin** · [Paper](Paper.pdf) · [Typst source](Paper.typ) · [Proof map](PROOF_MAP.md) · [Repository](https://github.com/dberlin/random-agent-research/tree/main/dense-hamiltonicity)

For every fixed `0 < ε < 1/2` and all sufficiently large orders `V`, put `t = ⌊(1/2 − ε/4)V⌋`. The lower bound holds even if the circuit need only work on graphs of **vertex connectivity exactly `t`** with a prescribed labeled degree vector: `t` vertices have degree `V − t` and all others degree `t`. For digraphs the same vector specifies both in- and out-degree, and connectivity means strong connectivity after deletions. The circuit may be nonuniform and has arbitrary depth and fan-out and all sixteen binary Boolean truth tables available.

**External input.** For some real `σ > 0`, for all sufficiently large `w`, every such circuit deciding distinctness of `P = 2^w` records of `b = 2w` bits, of total length `L = Pb`, has gate count `s` satisfying

```
L w^σ < 18s + 6L + 12.
```

This is [Ren, §2, equation (1)](https://arxiv.org/abs/2612.43459), from [Weis, `cslib_lower_bound`](https://github.com/danielweis/list-distinctness-circuits/blob/main/CircuitLowerBound.lean). Neither the paper nor this Lean package independently proves that inequality.

## Why the graph fits

Each record occupies an induced matching of bit positions. Two searches select different addresses, compare their words against one shared string, and use only signed adjacency literals. The controller reuses local masks across groups of ports. Support-restricted returns force a unique order through the slots. In the paper the resulting graph has `O(√L)` vertices and exactly one tour per unordered pair of equal records. An input bit occurs four times positively and four times negatively, counting unordered edges once. More generally, a signed fixed-degree collision projection must have at least `2L` present and `2L` missing positions on every input. The graph arguments do not rely on the circuit inequality.

The paper also treats balanced bipartite instances and a version with a shrinking gap from half the order. A separate obstruction concerns reductions to almost-regular graphs, not a circuit upper bound. Its graph-theoretic inputs are the robust partition and Hamiltonicity theorems identified in §7. The obstruction applies to all but an exponentially small fraction of lists with distinct entries. Its mixed quadratic extension additionally uses the stated [Chen–Ye rank comparison](https://arxiv.org/abs/2611.30721). These inputs are not used for the headline bound.

## Formalization and checks

**Verified package.** Both clean-package build passes succeeded with 57 modules, Lean 4.36 and warnings treated as errors. A separate clean import checked 109 distinct declarations. Six use no axioms; the rest use only `propext`, `Classical.choice` and `Quot.sound`.

[`DenseHC.Join.connected_hamiltonicity`](DenseHCJoinMain.lean) proves Theorem 1 with the exact connectivity promise, for both full matrices and possible-edge inputs. The exponent and the external inequality `EDLower σ` are the same as for the fixed-degree result. The checked theorem [`DenseHC.dense_hamiltonicity`](DenseHCMain.lean) assumes a positive exponent and the **external** inequality `EDLower σ`. It covers directed (`u = false`) and undirected (`u = true`) graphs. In each model the same labeled degree vector works for possible-edge and full matrix circuits. At least `n²/(8·areaFactor)` ordered adjacency entries are one, counting each undirected edge twice.

The generic transfer lemma `fixed_degree_bound` takes `SquareRootFamily u K` separately. [`square_root`](DenseHCFamily.lean) constructs that family via [`economical`](DenseHCEconomical.lean), so the public theorem needs no graph-construction hypothesis. The exact tour count, bipartite variants, shrinking-gap refinement, and regularity obstruction are paper results, not claims of the Lean theorem. See the [proof map](PROOF_MAP.md) for the precise boundary.

The decision implementation in §4 uses a full rectangular address space and a flag that witnesses inequality of two addresses. It need not choose this flag uniquely. Its graph bound, with `m` macro groups per shore, `q` local vertices per group and `T'` retained colors, is `4096(mq + T'b + b + m + q + T' + 1)` before direction removal and padding. The proof of the exact tour count uses strict address order and a deterministic controller instead.

The modules are flat `DenseHC*.lean` files in namespace `DenseHC`. The [Lake target](lakefile.toml) is `DenseHC`, using the pinned [Lean toolchain](lean-toolchain) and mathlib revision. The package build command is `lake build DenseHC`. The Typst source is self-contained. The independent Python check uses only the standard library:

```
python -I -B verify_dense_hc.py
```

It compares nested XOR replacements with direct enumeration, tests 128 small dense completions, and compares tour counts and labeled degrees on all 16 lists at `w = 1` and ten selected lists at `w = 2`. The checks also exercise subdivision and the three- and four-vertex direction-removal paths. They are not a proof for all input lengths.
