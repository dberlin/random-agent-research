# Proof map

## Precise theorem boundary

**Verified package.** Both clean-package build passes succeeded with 57 modules, Lean 4.36 and warnings treated as errors. A separate clean import checked 109 distinct declarations. Six use no axioms; the rest use only `propext`, `Classical.choice` and `Quot.sound`.

**Theorem 1.** [`DenseHC.Join.connected_hamiltonicity`](DenseHCJoinMain.lean) assumes `0 < σ`, `EDLower σ` and `0 < ε < 1/2`. At every sufficiently large `n`, set `t = ⌊(1/2 − ε/4)n⌋`. The witness satisfies `Profile t G`, `Connected t G` and `¬Connected (t+1) G`. Exactly `t` vertices have degree `n−t`; all others have degree `t`, with both margins fixed. For each encoding the circuit must work only on legal graphs of the same labeled degrees surviving fewer than `t` deletions. The profile rules out connectivity `t+1` on this whole class. Directed inputs use strong connectivity. The same family works in both modes.

[`DenseHC.dense_hamiltonicity`](DenseHCMain.lean) assumes `0 < σ` and the external distinctness inequality [`EDLower σ`](DenseHCRate.lean), as in the first step of Theorem 1 (§5). The check proves the implication, not `EDLower σ` itself. `u = false` denotes directed inputs and `u = true` symmetric inputs. For all sufficiently large `n` there is one legal graph `G` with `n² ≤ 8 · areaFactor · volume G`. Here `volume` is the sum of the out-degrees. Every promise circuit deciding Hamiltonicity on its labeled degrees has size at least `c n² (Nat.log 2 n)^σ`, with a common positive `c` for both matrix and possible-edge encodings. The paper-only variants are listed below.

`SquareRootFamily` means that for `w ≥ 1` and `K · (2^w · 2w) ≤ n²` there exists a `SignedReduction (Fin (2^w)) (Fin (2*w)) (Fin n) u`. The fields require a matrix-valued input map, one-bit dependence at each position, looplessness and symmetry when requested, constant in/out-neighborhood cardinalities, and ordinary Hamiltonicity equivalent to failure of distinctness for every input. It is a premise of the generic transfer lemma `fixed_degree_bound`, **not** of `dense_hamiltonicity`. The latter applies `volume_bound` to `square_root u`. The assembly uses the rectangular decision controller in §4, not the unrestricted truth table.

## How the finite budget enters the bound

For fixed `w` let `b = 2w`. Write `m` for the number of macro groups on each shore, `t` for the retained number of matching colors and `q = (2k)^k` for the local shore size. `Parameters.shape` chooses `m²t = 2^w`, at least `b` orientations and an absolute `factor` satisfying

```
[4096 (m q + t b + b + m + q + t + 1)]² ≤ factor · (2^w b).
```

`Layout.build` applies this cost model to the compiled graph. The pairing has no invalid addresses: all triples are assigned to records by an equivalence. `fill_order` reserves a factor of three in the order for the direction-removal paths. Hence `areaFactor = 9 · factor` suffices for either mode, and `transfer_at_scale` retains the chosen width `w` with `areaFactor · L ≤ n² < 4 · areaFactor · L`. `dense_at_order` combines that inequality with the elementary `L ≤ 2 · volume` estimate. The sharper `2L ≤ volume` estimate in `DenseHCSwitchCount` is separate and not needed for the headline.

## Modules and mathematical interfaces

All declarations below are under `DenseHC`. The links describe source dependencies and statements, not a separate claim of successful compilation.

| Paper argument | Lean module and declarations | Scope |
|---|---|---|
| Input and basis | [DenseHCCircuit](DenseHCCircuit.lean): `HasCircuit`, `PromiseCircuit`, `Signed`, `Distinct`, `ed_of_hc` | Shared binary gates; a signed substitution and output complementation cost at most one additional gate. |
| Circuit rate | [DenseHCRate](DenseHCRate.lean): `EDLower`, `transfer_at_scale`, `transfer_rate`; [DenseHCHeadline](DenseHCHeadline.lean): `SignedReduction.lower`, `fixed_degree_bound` | Quantified external premise, order interpolation and asymptotic implication on one fixed degree vector. |
| Encodings | [DenseHCEdges](DenseHCEdges.lean): `compress_legal`, `EdgeCircuit.matrix`, `edge_bound` | Restrict to ordered nonloops in directed matrices and strict upper triangles in symmetric matrices, preserving cost. |
| Explicit density | [DenseHCSensitive](DenseHCSensitive.lean): `distinct_sensitive`, `Signed.sensitive`; [DenseHCDensity](DenseHCDensity.lean): `SignedReduction.dense`; [DenseHCSwitchCount](DenseHCSwitchCount.lean): `SignedReduction.sharp_density` | Distinctness depends on every bit. Signed positions can be charged to just one bit. Fixed row and column counts strengthen the lower bound to two present ordered positions per bit. |
| Same-scale transfer | [DenseHCScale](DenseHCScale.lean): `dense_at_order`; [DenseHCVolumeBound](DenseHCVolumeBound.lean): `volume_bound` | At one list width and one labeled vector, ordered adjacency volume is at least `n²/(8K)` and the lower bound holds for both matrix and possible-edge encodings. |
| Tours | [DenseHCGraph](DenseHCGraph.lean): `OneCycle`, `Tour`, `Hamiltonian`, `SameDegrees` | A successor map has no proper nonempty successor-closed set. Surjectivity and, on a finite type, injectivity follow. On symmetric graphs this is a decision predicate; reversal is not quotiented in Lean. |
| Induced packing | [DenseHCPacking](DenseHCPacking.lean): `productPacking`, `Packing.cross` | Given injections of records into macro addresses and of bit positions into orientation vectors, pairing recovers its address and mismatched orientations cannot cross. |
| Numerical estimates | [DenseHCParameters](DenseHCParameters.lean): `Parameters.matching_bounds`, `Parameters.small_overhead`, `Parameters.macroBound` | Integer estimates with explicit premises on the alphabet, orientation count and word length. |
| Active ports | [DenseHCPorts](DenseHCPorts.lean): `Packing.data_literal`, `row`, `column`, `active_data`, `two_searches` | Signed data blocks, both margins, the equal-index test and two ordered searches with a shared string. |
| Compressed spine | [DenseHCSlots](DenseHCSlots.lean): `slots_iff`; [DenseHCSpine](DenseHCSpine.lean): `spine` | A slot either takes its bypass or inserts a satellite before its successor. The cycle criterion is an injective assignment covering exactly the activated slots. |
| Logic and searches | [DenseHCLogic](DenseHCLogic.lean): `routing_beside`, `exactlyOne`, `tupleCode_iff`; [DenseHCSearch](DenseHCSearch.lean): `Packing.routing_test`, `search_tour` | Disjoint matching composition, owner-based exactly-one, unique tuple selection and the activated-tour criterion. The latter alone is not unrestricted HC. |
| Degree invariants | [DenseHCUniform](DenseHCUniform.lean): `Uniform.fixed`, `Uniform.signed`; [DenseHCDegrees](DenseHCDegrees.lean): `Packing.search_uniform` | A row or column permutation fixes all constant-one positions. The reference input is the all-zero list. |
| Three-vertex switch | [DenseHCXor](DenseHCXor.lean): `Switch.forced`, `contract_tour`; [DenseHCExpand](DenseHCExpand.lean): `Switch.expand_contract`, `contract_expand`, `xor_iff` | Forced traversal, orientation, contraction, expansion, and inverse maps. |
| Repeated switches | [DenseHCMarks](DenseHCMarks.lean): `Switch.uniform`, `Marks.proxy_hit`, `Marks.add_iff`; [DenseHCCompile](DenseHCCompile.lean): `Marks.compile`, `compile_slots` | Fixed representatives with distinct tails remain valid under repeated constraints. Each XOR adds three vertices. |
| Controller compilation | [DenseHCController](DenseHCController.lean): `Controller.compile` | Exactly-one lists of signed literals and output pins compile to ordinary HC. For `S` data positions, `B` data satellites, `O` literal occurrences, `M` lists and `X` variables the order is `4(S+O)+3X+B+M`. |
| Finite reduction | [DenseHCTable](DenseHCTable.lean): `Table.realizes`; [DenseHCReduction](DenseHCReduction.lean): `Packing.compile_reduction`, `finite_reduction` | An explicit truth table realizes all legal masks. Its size is not the bound of §3. The generic reduction also accepts any controller satisfying the address-only `Implements` predicate. |
| Returning satellites | [DenseHCRigid](DenseHCRigid.lean): `Packing.rigid`, `return_assignment`, `rigid_tour` | Given activated slots, the return assignment has the same image as the outgoing assignment. Rigid support then forces the same assignment in both directions. |
| Factored logic | [DenseHCEncode](DenseHCEncode.lean): `Encoded.combine`, `Encoded.hide`; [DenseHCGates](DenseHCGates.lean): `Encoded.gates`, `Encoded.scatter` | Exact-one lists with charged auxiliary bits, conjunction gates, and one-use lookup occurrences. |
| Local and macro masks | [DenseHCMasks](DenseHCMasks.lean): `Masks.lookup`; [DenseHCDecoder](DenseHCDecoder.lean): `Masks.decode`, `Masks.different` | Compute one bank of masks per color selector, AND with macro flags, and choose one flag witnessing distinctness. |
| Rectangular construction | [DenseHCLayout](DenseHCLayout.lean): `Layout.read_iff`; [DenseHCFactored](DenseHCFactored.lean): `Layout.test_iff`, `Layout.encoded`; [DenseHCEconomical](DenseHCEconomical.lean): `economical` | For record equivalence `I ≃ M × M × T` and given color/orientation injections, the factored graph has order at most `4096(mq + Tb + b + m + q + T + 1)`. This decision variant may have several choices of distinguishing flag and does not assert parsimony. |
| Direction removal | [DenseHCTriple](DenseHCTriple.lean): `triple_iff`; [DenseHCUndirected](DenseHCUndirected.lean): `Uniform.triples`, `undirectedReduction` | Forced paths in a symmetric graph and global orientation up to reversal, with preservation of one-bit dependence and fixed degrees. |
| Quantitative choices | [DenseHCShape](DenseHCShape.lean): `Parameters.rectangle`, `Parameters.shape` | Choose a power-of-two number of colors and equal macro dimensions, absorbing the finitely many small cases in a common constant. |
| Padding and order | [DenseHCPad](DenseHCPad.lean), [DenseHCOrder](DenseHCOrder.lean): `Pad.any_order` | Subdivision of an available undirected edge, stability and transfer by a vertex equivalence. |
| All-order family | [DenseHCFamily](DenseHCFamily.lean): `fill_order`, `square_root` | Combine the shape and controller bounds, force triples, subdivide and relabel. A symmetric hard subfamily also gives a lower bound for circuits on the whole directed degree class. |
| Fixed-degree bound | [DenseHCMain](DenseHCMain.lean): `dense_hamiltonicity` | Apply `volume_bound` with `K = areaFactor` to the constructed family. |
| Path instance | [DenseHCJoinTriangle](DenseHCJoinTriangle.lean), [DenseHCOpen](DenseHCOpen.lean), [DenseHCPath](DenseHCPath.lean): `Join.Ready.path_order` | Open a forced path, keep triangle-free support and pad to the required order. |
| Degree and deletion promises | [DenseHCJoinDegree](DenseHCJoinDegree.lean), [DenseHCJoinConnected](DenseHCJoinConnected.lean), [DenseHCJoinExact](DenseHCJoinExact.lean): `Join.both_counts`, `Join.connected`, `Join.Profile.upper` | Compute both margins, prove connectivity after fewer than t deletions and exhibit a separating set of size t. |
| Completion | [DenseHCJoinTour](DenseHCJoinTour.lean), [DenseHCJoinFamily](DenseHCJoinFamily.lean), [DenseHCJoinBound](DenseHCJoinBound.lean): `Join.tour_iff`, `Join.hard_at_order` | The added parts force one spanning path; the reduction preserves the circuit size up to output complementation. |
| Theorem 1 | [DenseHCJoinScale](DenseHCJoinScale.lean), [DenseHCJoinMain](DenseHCJoinMain.lean): `Join.orders`, `Join.shrink`, `Join.connected_hamiltonicity` | Fit the path instance at order n+1−2t and transfer the bound at the same width to matrix and packed inputs. |

## Not claimed as end-to-end Lean results

The Lean decision variant does not assert the full bijective count of Theorem 2, nor does it count undirected tours modulo reversal. Bipartite variants, the shrinking-gap refinement, the completion multiplicities, the regularity obstruction and its quadratic extension are paper results. The independent finite-instance checker is not a Lean proof. The ED inequality remains an external hypothesis throughout.
