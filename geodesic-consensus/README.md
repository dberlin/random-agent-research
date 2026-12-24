# Geodesic instability of binary consensus

[Paper](Paper.pdf) · [Typst source](Paper.typ)

A Boolean rule must take opposite values on the radius-`T` balls around the two constant words. From each start, maximize the number of colour changes over orders that flip each bit once. For every `1 ≤ T < N/2`, the expected maximum is `Ω(T^(1/5) / log₂(2T)^(2/5))` on the uniform cube and on every uniform layer `|N−2w| ≤ T/2`. Theorem 1 also gives a strict lower-tail estimate. It does not assert the conjectured `2T+1` worst-case value or a bound at every start.

The block theorem gives two distinct deductions. Complementary pairs keep a prescribed layer fixed. The whole-cube bound follows directly by taking singleton blocks, allowing a mark to equal a sign; it needs no concentration loss outside the central layers.

Theorem 3 gives sharp order `min(r, √(pr))` for the largest Lᵖ deficit on one or two free layers (`r=T+1`). Theorem 4 gives a `2T−o(T)` lower guarantee for the best start when `N−2T=o(T^(1/5))`, with a moment bound on every layer. Neither asserts exact equality in general.

Theorem 5 proves the sharp minima 11, 13 and 15 for `(N,T) = (12,5), (14,6), (16,7)`. The first two remain sharp with a well-ending order from the middle layer; the last allows the best start. All three are proved in Lean, including attainment by a rule ignoring one site.

See [Fernandes and Stein, Problem 1.1 and Conjecture 1.2](https://arxiv.org/abs/1102.4100) for the model and conjecture.

## Lean scope

`Geodesic.lean` defines actual physical bit flips, counts consecutive changes and maximizes over full permutations. `prefix_le` completes any nonrepeating prefix. `Reached` records the existence of a single origin and a prefix confined to retired bits. `Reached.bound` caps its rank by the original low-start bound. `Reached.extend` proves the endpoint-discrepancy rule for fresh bits, including zero flips; `Reached.via` earns two changes through a physical interval witness.

`Masks.lean` and `Projection.lean` prove the labelled-mask laws and the low-start projection estimate from the fair sign law. `Segments.lean` bounds moves up to the first failed projection and prices each restart. `Movement.lean` sums the conditional costs using stationarity for each fixed chunk. `Physical.lean` derives `Swaps.movement_le` for permutations with physical interval witnesses, without assuming a move budget.

`IntervalHull.lean` proves `opposite`: if all pair intervals of a family lie in a set strictly smaller than four thirds of the family, two members span its entire coordinate hull.

`Matching.lean` constructs maximal swaps. `Boxes.lean` obtains one live box for a whole exterior fiber, including all physical fillings of its variable sites. `Alignment.lean` proves `Chart.alignment`: the same boxes for all positive mask rates, with mean failure count at most `256 (⌊K/2⌋+1) (1+ln(1/c)) p |L|`. It requires no matching or box hypothesis.

`TwoPoint.lean` proves the scalar two-point power inequality and its bilinear form. `Noise.lean` tensorizes the latter for pairs of events, then proves `noise_bound`: the probability of simultaneous membership in a fixed event of mass M before and after rate-t resampling is at most `M^(2/(2-t))`.

`Frozen.lean`, `Signatures.lean` and `Return.lean` compare fixed-subcube noise to the draw freezing all source flags. `dense_restriction` extracts a high-density pinning from a lower bound on the probability that both ends retain enough common flags. The upper and lower signature sums use the same unconditioned law.

`Refresh.lean` derives a stationary proposal for every fixed chunk from the common boxes. `Degree.lean` bounds the mass of live inputs with many nonfree sites by counting disjoint changes to frozen signs and averaging their reciprocal weight over the Bernoulli masks.

`Probe.lean`, `Reset.lean` and `ResetCost.lean` prove the independent-probe drift bound and density reset. For a dyadic inverse rate `M = 2^u ≥ 2` at least 64 times the alignment price, `Refresh.dyadic` uses `h = 1024 M² (u+1)`. From live mass at least `2^(-4h)` it fixes at most `32 (h+1) M` signs to reach density above `2^(-h)`. The constants use a dyadic choice instead of the paper’s real-valued rate.

`MaskVariance.lean` and `Gain.lean` derive the variance bound and diminishing projection gains directly by conditioning on a mask bit and composing coordinate averages. `Choice.lean` proves the logarithmic projection gain on a successful mask or a single site, and obtains a nonempty all-mark step above the dimensional cutoff.

`Slice.lean` and `Stretch.lean` track genuine sign assignments, prove rank promotion from a density drop, and terminate the all-mark stretch. `Potential.lean`, `Batch.lean` and `Stages.lean` bound the number of resets and rank stages. `Source.prescribe` obtains a live physical filling with at most `(K+1) * stageCost u` signed exceptions under the dyadic scale and density hypotheses.

`Parameters.lean` converts this budget to the real parameters of Theorem 1. `Consensus.fair_tail` and `Consensus.layer_tail` prove its strict tail with the stated `2^(-142)` threshold. `Orbit.lean` proves uniformity by permutation averaging, so different pairings may use different live colours. `Expectation.lean` gives the explicit lower bound `growth T / 2^32` in `Consensus.fair_mean` and `Consensus.layer_mean`.

`Warm.lean` proves Theorem 2 as `Chart.prescribe`, including the original `2^(-⌈2^60 A² ℓ(A)⌉)` live-density threshold and `2^140` budget coefficient. Nine initial resets retain the original low-start population. Use the physical bits of the blocks as the coordinate type, restricting the rule to its fixed exterior first. Theorem 1 needs only majority density.

Theorems 3 and 4 have finite bounds in Lean. `Band.lean` proves reversal invariance of the physical deficit. `Repairs.lean` proves `Band.one_loss` and `Band.two_loss`: every alternating reference order gives an actual physical order paying only the indicated swap mismatches or eligible turns plus endpoint charges.

`TagTransport.lean` couples the incoming and outgoing sites at a single vertex. `Transport.incoming` and `Transport.outgoing` give both joint site and tag marginals, including zero-mass tags. `Transport.disagreement` identifies the mass of unequal tags with half the sum of absolute tag-mass differences.

`PathTransport.lean` proves `Transport.Flow.bill`: a bound on each supported history passes to the sum of the unconditional transition costs without conditioning on earlier successes.

`Split.lean` proves the finite-population second moment directly by averaging over a weight layer (`Split.centered_square`, `Split.binary_square`) and bounds the sum of the two eligible incidence terms by `1/√2` (`Split.incidence`).

`SplitBoundary.lean` counts exchanges on that same layer. `Split.by_parts` gives discrete integration by parts for arbitrary functions of the selected red count. `Split.absolute_sum` gives its exact absolute first moment from the single atom at the floor of the mean, before the asymptotic estimate.

`SplitAtoms.lean` proves the hypergeometric count by splitting an actual word into two subsets. `Split.mean_variation` gives the normalized mean variation in binomial coefficients.

`SharpAtom.lean` proves `Split.factorial_atom`, a finite upper bound with the Gaussian constant for every positive two-by-two table. Pairing each margin with a distinct cell cancels the four numerator Stirling corrections.

`SharpSplit.lean` proves `Split.sharp_mean` for every red count, including zero and the entire population. The determinant remainder costs at most twice the sum of the reciprocal side sizes.

`SharpSum.lean` telescopes arcsine increments to bound the sum of the reciprocal geometric means by π. `Split.rounding_sum` bounds the additive cost by `4(1 + log r)`.

`SharpOne.lean` proves `Reference.one_mean` on the actual middle layer: the mean deficit is at most `√(π/2) √(r+1) + 4(1 + ln r)`.

`Incidence.lean` proves `Reference.credit_pair` by averaging flipped neighbours over permutations. `LinearTurn.lean` bounds the cost at an eligible centre by the sum of the two endpoint probabilities times half the leading weight, plus the rounding error. `SharpTwo.lean` proves `Reference.two_mean` on either free layer separately: the mean deficit is at most `2 + √π √(r+1) + 8(1 + ln r)`.

`SplitMoments.lean` bounds consecutive even moments of the unnormalized count difference by pairing upward and downward exchanges and bounding their total rate.

`SplitTail.lean` sums that recursion. `Split.exp_variation` bounds the mean of `exp(min(k,q−k) δ²/4)` by 2 for every binary population and every nontrivial split.

`SplitMixture.lean` proves the conditional and weighted Jensen steps (`Split.aggregate`). `Split.binary_aggregate` derives the same bound of 2 for the normalized total charge when each conditional split becomes uniform on averaging the starts. It does not assume independence.

`Reference.lean` proves the two conditional laws under a common uniform relabelling of a fixed start, vertex and marked site. Given the vertex, the split by original colour is uniform on its layer. Given both words, the marked site is uniform on its joint colour class. The identities include empty conditioning events without division. Connecting the successive edge laws to the physical path bill remains separate.

`ReferencePrice.lean` averages over all relabellings with a given start. `Reference.mean_price` expresses the mean charge exactly as a vertex-layer average of the hypergeometric boundary atom. `Reference.exp_bill` proves the exponential estimate for a sum of these conditional charges, with arbitrary vertex-dependent binary labels, repeated turns and no independence assumption. Bounding the physical deficit by that sum is a separate step.

`MarkedSites.lean`, `BinaryMatching.lean` and `ReferenceFlow.lean` connect the price to consecutive choices. At each turn the relabelling may change but must preserve the start and current vertex. `Reference.Switch.coupling` gives both conditional marginals and the exact mismatch cost. `Reference.Switch.bill` and `.moment` apply to any deficit bounded by the mismatch count along every compatible sequence.

`ZigTransfer.lean` constructs a physical order from a sequence of compatible relabellings. The sites still to visit are precisely those whose current bit agrees with the start. `Reference.two_template` applies the two-layer repair to give the exponential bound for the positive part of the deficit minus two, at the scale of a full alternating template.

`TwoLayers.lean` constructs that template on either free layer. Each split size from 1 through r occurs twice. `SplitBudget.lean` sums the inverse square roots from both ends, giving `Reference.two_layers`, the two-layer exponential estimate in Theorem 3 with denominator `128(r+1)`. No choice of order or coupling is assumed.

`OneLayer.lean` couples only at the intermediate deletion vertices. `Reference.paired_order` reconstructs both physical flips of each pair and charges one split per pair. `Reference.one_layer` proves the one-layer exponential estimate in Theorem 3 with denominator `32(r+1)` and no additive loss.

`ParityDeficit.lean` proves the deterministic part of the matching example. For any marked set, `MarkedParity.lower` bounds the absolute imbalance by the deficit in even dimension and by the deficit plus one in odd dimension. A potential changes only on silent edges, by at most one per edge.

`SignTail.lean` and `RandomMarks.lean` give an alternative to estimating individual hypergeometric atoms. Average over independently marked sites, then fix one marked set for the entire start layer. `MarkedParity.witness` gives a lower tail of at least `exp(-2Nt²)` for `2D+3 ≥ Nt/8` when `0 < t ≤ 1` and `Nt² ≥ 8`. The table may depend on the threshold.

`DeficitMoments.lean` proves the sharp order in Theorem 3 for every real `p ≥ 1` and `r ≥ 1024`. On either free layer, `Moments.upper` bounds every admissible table by `64 min(r, √(pr))` and `Moments.lower` gives one table attaining at least `exp(-16) min(r, √(pr))/32`. The same witness works on the complementary layer by reversal.

`Settings.lean` gives the conditional law on changing settings, a distinct null tag and the common-reference second moment at most `4H`. `GroupBias.lean` controls the signed bias of a group at a uniform endpoint. `GroupEdges.lean` counts the actual changing edges at each level and telescopes their signed increments. `Settings.rare_sites` proves that fewer than `64H²` sites have change probability below `1/(2H)` for the specified uniform mixture of levels.

`Exposure.lean` averages over permutations fixing the exposed sites. `ExchangeTail.lean` exposes the smaller colour class and bounds the centred moment generating function of any exchange-Lipschitz split statistic. Symmetrizing each increment costs a factor four in the exponent compared with the paper’s interval estimate.

`VectorSplit.lean` bounds the mean variation of the two class averages using a common reference law. `TagMoments.lean` combines exchange concentration with that mean for real `p ≥ 1`. `Settings.variation_moment` applies this to changing settings including the null tag, with bound `(2√H + 2√p)/√h` for smaller class size `h`.

`SettingFibre.lean` identifies the mismatch cost inside each joint start and vertex fibre. `SettingFlow.lean` couples the relabelling and setting together, preserving both edge laws and charging the exact start-conditional variation. In `SettingCharge.lean`, `Reference.Switch.setting_moment` bounds the real `p` norm of that mismatch cost on the actual start layer by `(2√H + 2√p)/√h`. It uses the uniform split at the observed vertex, not at a fixed start.

`SettingPacket.lean` joins consecutive turns with matching edge laws. `Reference.Switch.Packet.failure` charges the absence of a common eligible setting to a null launch or an internal mismatch. `Packet.transfer` retains the terminal continuation price and forgets the tag at the packet boundary. The physical routing and fallback inequalities are still hypotheses of this transfer.

`SettingSum.lean` sums the start-conditional mismatch prices in the real `p` norm on the start layer for every `p ≥ 1`, including an empty family. Each turn may have its own menu and threshold. No independence between turns is assumed.

`BufferLaw.lean` samples a legal level and then a uniform setting on it. `Settings.Buffer.probability` recovers the exact change probability under any labelling of the buffer and launch site. `Settings.Buffer.launch` bounds the average null mass on a fixed union by `64H²/(a+1)`. `Settings.Buffer.balanced_launch` in `BufferLaunch.lean` proves the same bound at each physical start under uniform compatible relabelling of the whole template. It swaps the distinguished site with each original buffer zero, leaving the exterior unchanged.

`PacketRoute.lean` constructs the buffer detour and fallback with the same endpoint, starting from a fresh active path. `Segment.trans` proves that concatenation cannot reuse a site, `Segment.lift` embeds the path in a larger cube and `Segment.finish` compares it with the optimum.

`PacketReplay.lean` derives both routes from compatible oriented turns. `Reference.Switch.Packet.success` counts all `n+2` active changes using the actual endpoint colours at one setting. `failure_route` reaches the same terminal word without assuming a successful setting.

`PacketCredit.lean` takes the best score from the original start to the current word without repeating a site. `Reference.Switch.Packet.credit_transfer` applies the packet bill to this score in the full physical cube, with arbitrary earlier buffers frozen. No continuation inequality is assumed.

`PacketSchedule.lean` telescopes physical credits at matching boundaries. `Reference.Switch.Schedule.bill` charges each null launch its own packet length and each mismatch at most the packet cap. `Schedule.moment` sums the real moment costs over all internal turns.

`ActiveOrder.lean` constructs any positive number of insertion-deletion pairs up to the smaller original population. `upper_price` and `lower_price` compute the exact inverse scales, including unequal populations.

`ActivePacket.lean` turns any nonempty consecutive interval of pairs into a packet for a reversal-invariant menu. `chain`, `first` and `last` verify the physical order and its two boundaries. `packet_price` sums the inverse scales exactly, omitting one lower turn at the right boundary.

`PacketCuts.lean` partitions `k` pairs into at most `P` nonempty packets whenever `k ≤ P*b`, with no padding in the final packet. `Cuts.length` counts exactly `2*k` active flips and `Cuts.price` bounds the total inverse scale by the two population sums.

`PacketBank.lean` installs the packets in an arbitrary physical layout. `Bank.schedule` proves that entry and exit words agree across changes of buffer. `Bank.bill` and `Bank.moment` give the active flip and mismatch bounds for that layout.

`LayoutMean.lean` proves `Reference.layout_moment`: a uniform bound for each fixed layout transfers to the physical starting layer after conditioning on the observed start.

`LaunchSite.lean` identifies the physical change event by exposing the launch site beside its buffer. `LaunchSite.price` bounds the null mass conditional on the original start, allowing the current exterior to differ.

`BankLaunch.lean` proves `Bank.launches` for every physical start and every compatible active weight. It charges the actual length of each packet, including a short final packet.

`BankBill.lean` combines both charges. `Bank.pointwise` bounds the deficit of the original rule at each start, and `Bank.cost_moment` bounds the remaining random cost on the physical layer.

`PacketBound.lean` proves `Reference.packet_bound`, the finite estimate (2) on every free layer for real `p ≥ 1`. It constructs the layout and order for any `r ≤ P*b` and `a*P < r`.

`PacketScale.lean` takes `t = 1/ρ ≥ 8`. `PacketScale.slots` rounds all three integer parameters and `PacketScale.optimize` bounds the resulting bill by `265r/t`.

`FreeRate.lean` proves `Growing.free` for every free layer when `1 ≤ r` and `s ≤ r`, with no restriction on real `p ≥ 1`. The bound is `265 r^(5/6) H^(2/3) (H+p)^(1/6)` with `H = s+2`.

`InnerCube.lean` uses a `2u`-site subcube in both parities. `Growing.inside` lifts every inner order after setting the exterior, `Growing.inner_band` checks the two forced colours with width `2H`, and `Growing.transfer` averages over layouts.

`Growing.lean` proves the moment inequality in Theorem 4. `Growing.all_layers` bounds the norm of `(2u+1-W)₊` by `531 (u+1)^(5/6) H^(2/3) (H+p)^(1/6)` on every starting layer, including both poles.

`GrowingTail.lean` proves `Growing.exceptional` for the fraction of the entire `r`-layer with `W ≤ (2−ε)r`. The constants in Theorem 4 can be taken as `c₂ = (1/(1062e))^6` and `c₁ = c₂^(1/5)`.

`BestStart.lean` proves the finite radius-layer lower bound (`Growing.best_start`) and constructs majority on `2T+1` sites (`Growing.majority_upper`). `Growing.leading_term` gives the uniform ε form of the minimax conclusion: for all large `T` and `1 ≤ H ≤ δ T^(1/5)`, every table has a start above `(2−ε)T` and one table keeps every start at or below `(2+ε)T`.

`Origins.seven_origins` in `SevenOrigins.lean` proves that every binary colouring of the triples of a seven-element type has at least 18 distinct starts of monochromatic three-swap paths to disjoint triples. `OriginSharp.lean` proves equality for parity on any three marked sites (`parity_exact`) and the complementary four-set result (`four_origins`, `four_exact`). The physical flip bounds in dimensions 12, 14 and 16 are separate.

For the isolated case, `OriginBoard.lean` bounds the compatible complementary blocks by nine. `OriginArea.lean` counts the squares actually covered and proves `OriginBoard.isolated`: at most 17 entries including the centre, the single moves and the compatible double moves. `OriginChart.lean` and `OriginFamily.lean` give the bound for any 2-intersecting family of four-sets on eight sites. `Origins.isolated_triples` in `OriginLift.lean` lifts both colours at once: at most 17 triples can have all their disjoint neighbours of the opposite colour.

`OriginLanes.lean` proves that every assignment to the remaining triples occurs in a bit position and that the parallel counter's acceptance implies at least 18 successes there. `OriginCheck.lean` verifies the unit swaps, disjoint endpoints and equal colours. `Origins.Check.certified` in `OriginPatterns.lean` checks the 58 listed interiors with every assignment to the 15 spare-site triples.

`OriginConflict.lean` and `OriginSymmetry.lean` check that each of the `2^18` interior assignments either gives a path between the red poles or is covered by a representative under an actual site permutation. `OriginTransfer.lean` transfers each witness and counts its start only once. `SevenOrigins.lean` labels any same-colour disjoint pair with a failed start as the two poles, so the argument covers arbitrary tables.

`FiveOrigins.lean` proves that at least six pairs on five sites start monochromatic two-swap paths to disjoint pairs. `Junctions.lean` counts common starts for the two arms in a product colouring: at least 40 for five plus seven sites and 35 for seven plus seven sites. These counts are for intact products.

`EightOrigins.lean` counts starts among the 70 four-sets of eight sites. `Origins.Eight.counts` gives `G ≥ M ≥ 36` and `M + G ≥ 72`, with overlaps counted twice. Here `M` permits three monochromatic swaps and `G` permits four swaps with at most one switch. `Origins.Eight.sharp` attains both minima at once by parity on four sites. `Origins.Eight.both` gives at least 140 common starts on any eight-plus-eight product.

`OriginPayment.lean` and `OriginSplice.lean` route each swap through a prescribed ball and concatenate at the common start. An order of the right length between antipodes cannot reuse a site. `Origins.twelve` and `Origins.fourteen` give well-ending orders with at least 11 and 13 changes respectively. `Origins.sixteen_run` gives six fully paid swaps, before completing the last four sites.

`OriginExact.lean` completes the sixteen-site order, allowing a start one layer below the middle if the seventh swap changes colour. `Origins.twelve_exact`, `Origins.fourteen_exact` and `Origins.sixteen_exact` prove the sharp values 11, 13 and 15, respectively. The first two use well-ending orders, the last uses the best start. Each upper witness ignores one site.

`OriginPlacement.lean`, `OriginHistory.lean` and `OriginErasures.lean` prove the deletion guarantees `Origins.Erasure.twelve`, `.fourteen` and `.sixteen`. Every visited middle vertex survives; final distance equals the number of swaps. Only the seventh swap on sixteen sites may switch colour. These claims concern the histories, not a completion avoiding holes.

`OriginFrozen.lean` proves the separate fixed-site version on sixteen sites. `Origins.Erasure.frozen` keeps an arbitrary ordered pair present and absent throughout. `Origins.Erasure.poles` chooses the pair inside the first pole and avoids both families of translates simultaneously.

Build with `lake build`. `Axioms.lean` prints the dependencies and the two prefix extension statements.
