module

public import Geodesic
public import Masks
public import Projection
public import Segments
public import Movement
public import Physical
public import IntervalHull
public import Matching
public import Boxes
public import Alignment
public import TwoPoint
public import Noise
public import Frozen
public import Signatures
public import Return
public import Refresh
public import Degree
public import Probe
public import Reset
public import ResetCost
public import MaskVariance
public import Gain
public import Choice
public import Service
public import Slice
public import Stretch
public import Potential
public import Batch
public import Stages
public import Parameters
public import Warm
public import Fair
public import Orbit
public import Layer
public import Expectation
public import Repairs
public import PathTransport
public import Settings
public import OriginExact
public import EightOrigins
public import OriginFrozen
public import SplitMixture
public import Reference
public import ReferencePrice
public import MarkedSites
public import BinaryMatching
public import ReferenceFlow
public import ZigTransfer
public import TwoLayers
public import OneLayer
public import ParityDeficit
public import RandomMarks
public import DeficitMoments
public import GroupEdges
public import ExchangeTail
public import TagMoments
public import SettingFlow
public import SettingCharge
public import SettingPacket
public import SettingSum
public import BufferLaw
public import BufferLaunch
public import PacketRoute
public import PacketReplay
public import PacketCredit
public import PacketSchedule
public import ActiveOrder
public import ActivePacket
public import PacketCuts
public import PacketBank
public import LayoutMean
public import LaunchSite
public import BankLaunch
public import BankBill
public import PacketBound
public import PacketScale
public import FreeRate
public import InnerCube
public import Growing
public import GrowingTail
public import BestStart
public import SharpAtom
public import SharpSplit
public import SharpSum
public import SharpOne
public import Incidence
public import LinearTurn
public import SharpTwo

@[expose] public section

open GeodesicConsensus

#print axioms Full.ends
#print axioms mem_orders
#print axioms prefix_le
#print axioms initial
#print axioms Reached.bound
#check Reached.extend
#print axioms Reached.extend
#check Reached.via
#print axioms Reached.via
#print axioms toss_restrict
#print axioms toss_union
#print axioms toss_fresh
#print axioms toss_later
#check projection_half
#print axioms projection_half
#print axioms Budget.segment
#print axioms Budget.future_le
#print axioms stationary
#check movement
#print axioms movement
#print axioms Swaps.trace
#print axioms Swaps.budget
#check Swaps.movement_le
#print axioms Swaps.movement_le
#check opposite
#print axioms opposite
#print axioms matching_exists
#print axioms Chart.swaps
#print axioms LiveBox.price
#check Chart.box
#print axioms Chart.box
#check Chart.alignment
#print axioms Chart.alignment
#check two_point
#print axioms two_point
#print axioms two_point_cross
#print axioms joint_bound
#check noise_bound
#print axioms noise_bound
#print axioms fair_pin
#print axioms frozen_bound
#print axioms freeze_more
#print axioms overlap_bound
#print axioms signature_upper
#print axioms signature_lower
#check dense_restriction
#print axioms dense_restriction
#print axioms Chart.refresh
#print axioms Refresh.stationary
#print axioms Refresh.packing
#print axioms reciprocal_moment
#check Refresh.high_degree
#print axioms Refresh.high_degree
#print axioms frozen_fair
#print axioms probe_miss
#check Refresh.drift_bound
#print axioms Refresh.drift_bound
#print axioms Refresh.return_total
#check Refresh.reset
#print axioms Refresh.reset
#print axioms allowance_small
#print axioms signature_gap
#check Refresh.restore
#print axioms Refresh.restore
#check Refresh.dyadic
#print axioms Refresh.dyadic
#print axioms mask_variance
#print axioms mask_choice
#print axioms gain_diminishing
#print axioms gain_spread
#print axioms mean_gain
#print axioms log_gain
#print axioms projection_choice
#print axioms Refresh.survival
#print axioms Refresh.failure
#print axioms nonempty_retirement
#check Refresh.sparse
#print axioms Refresh.sparse
#check Chart.service
#print axioms Chart.service
#print axioms Service.retire
#print axioms Service.advance
#print axioms Slice.service
#print axioms Slice.Extends.project
#check Slice.Extends.promote
#print axioms Slice.Extends.promote
#print axioms Slice.put_sign
#print axioms Slice.Pays.put
#print axioms Slice.Pays.prescribe
#print axioms Source.refresh
#print axioms Source.stretch
#check Source.finish
#print axioms Source.finish
#print axioms potential_mono
#print axioms potential_step
#print axioms potential_range
#print axioms sign_choice
#print axioms Source.push
#print axioms Source.steps
#check Source.batch
#print axioms Source.batch
#print axioms batch_capacity
#print axioms Source.amplify
#print axioms Source.stages
#check Source.prescribe
#print axioms Source.prescribe
#print axioms window_exists
#print axioms Window.fits
#print axioms Window.enough
#print axioms Window.cost
#print axioms Chart.low_tail
#check Consensus.fair_tail
#print axioms Consensus.fair_tail
#print axioms permuted_word
#print axioms orbit_identity
#print axioms layer_transfer
#print axioms paired_defeat
#print axioms paired_tail
#check Consensus.layer_tail
#print axioms Consensus.layer_tail
#print axioms growth_fifth
#print axioms growth_of_bill
#print axioms Consensus.mean
#check Consensus.fair_mean
#print axioms Consensus.fair_mean
#check Consensus.layer_mean
#print axioms Consensus.layer_mean
#print axioms Slice.keep
#print axioms Source.unpaid
#print axioms Source.prescribeFrom
#print axioms Window.initial_depth
#print axioms Refresh.warm
#print axioms Source.warm
#print axioms warm_budget
#check Chart.prescribe
#print axioms Chart.prescribe
#print axioms reverse_walk
#print axioms reverse_changes
#print axioms ones_opposite
#print axioms W_reverse_le
#print axioms deficit_opposite
#print axioms Full.loss
#print axioms ones_flip
#print axioms Zig.pair
#print axioms Band.off
#print axioms Band.swap_order
#print axioms Band.repair_order
#check Band.one_loss
#print axioms Band.one_loss
#check Band.two_loss
#print axioms Band.two_loss

#print axioms Transport.joint_nonneg
#check Transport.incoming
#print axioms Transport.incoming
#check Transport.outgoing
#print axioms Transport.outgoing
#check Transport.disagreement
#print axioms Transport.disagreement
#print axioms Transport.Flow.last
#check Transport.Flow.bill
#print axioms Transport.Flow.bill

#check Split.centered_square
#print axioms Split.centered_square
#print axioms Split.binary_norm
#check Split.binary_square
#print axioms Split.binary_square
#check Split.incidence
#print axioms Split.incidence

#print axioms Settings.reference_total
#print axioms Settings.law_nonneg
#print axioms Settings.null_mass
#print axioms Settings.supported
#print axioms Settings.law_total
#check Settings.square
#print axioms Settings.square
#print axioms Settings.telescope
#check Settings.exceptional
#print axioms Settings.exceptional

#check OriginBoard.nine
#print axioms OriginBoard.nine
#check OriginBoard.area
#print axioms OriginBoard.area
#check OriginBoard.isolated
#print axioms OriginBoard.isolated
#print axioms OriginBoard.Chart.blocks
#print axioms OriginBoard.Chart.covers
#check OriginBoard.Chart.bound
#print axioms OriginBoard.Chart.bound
#check OriginBoard.four_sets
#print axioms OriginBoard.four_sets
#check Origins.isolated_triples
#print axioms Origins.isolated_triples
#check Origins.Lanes.covers
#print axioms Origins.Lanes.covers
#print axioms Origins.Lanes.count_value
#check Origins.Lanes.enough_sound
#print axioms Origins.Lanes.enough_sound
#check Origins.Check.sound
#print axioms Origins.Check.sound
#check Origins.Check.certified
#print axioms Origins.Check.certified
#print axioms Origins.Check.read_encode
#print axioms Origins.Check.read_variable
#print axioms Origins.Check.survives
#print axioms Origins.Check.site_ok
#print axioms Origins.Check.move_ok
#check Origins.Check.represented
#print axioms Origins.Check.represented
#print axioms Origins.Check.raw_size
#print axioms Origins.Check.triple_size
#print axioms Origins.Check.transfer
#check Origins.Check.blocked_count
#print axioms Origins.Check.blocked_count
#check Origins.seven_origins
#print axioms Origins.seven_origins
#check Origins.parity_exact
#print axioms Origins.parity_exact
#print axioms Origins.four_count
#check Origins.four_origins
#print axioms Origins.four_origins
#check Origins.four_exact
#print axioms Origins.four_exact
#check Origins.Five.pair_origins
#print axioms Origins.Five.pair_origins
#print axioms Origins.simultaneous
#check Origins.triple_junctions
#print axioms Origins.triple_junctions
#check Origins.pair_junctions
#print axioms Origins.pair_junctions
#print axioms Origins.Paid.join
#print axioms Origins.Paid.reverse
#print axioms Origins.Paid.complete
#print axioms Origins.pay_swap
#print axioms Origins.pay_same
#check Origins.well_payment
#print axioms Origins.well_payment
#check Origins.twelve
#print axioms Origins.twelve
#check Origins.fourteen
#print axioms Origins.fourteen
#check Origins.sixteen_run
#print axioms Origins.sixteen_run
#check Origins.sixteen
#print axioms Origins.sixteen
#check Origins.twelve_exact
#print axioms Origins.twelve_exact
#check Origins.fourteen_exact
#print axioms Origins.fourteen_exact
#check Origins.sixteen_exact
#print axioms Origins.sixteen_exact
#check Origins.Eight.counts
#print axioms Origins.Eight.counts
#check Origins.Eight.sharp
#print axioms Origins.Eight.sharp
#check Origins.Eight.both
#print axioms Origins.Eight.both
#check Origins.Erasure.place
#print axioms Origins.Erasure.place
#print axioms Origins.Erasure.five
#print axioms Origins.Erasure.six
#check Origins.Erasure.twelve
#print axioms Origins.Erasure.twelve
#check Origins.Erasure.fourteen
#print axioms Origins.Erasure.fourteen
#check Origins.Erasure.sixteen
#print axioms Origins.Erasure.sixteen
#check Origins.Erasure.frozen
#print axioms Origins.Erasure.frozen
#check Origins.Erasure.poles
#print axioms Origins.Erasure.poles
#check Split.by_parts
#print axioms Split.by_parts
#check Split.absolute_sum
#print axioms Split.absolute_sum
#check Split.atom_count
#print axioms Split.atom_count
#check Split.mean_variation
#print axioms Split.mean_variation
#check Split.moment_step
#print axioms Split.moment_step
#check Split.exp_variation
#print axioms Split.exp_variation
#check Split.aggregate
#print axioms Split.aggregate
#check Split.binary_aggregate
#print axioms Split.binary_aggregate
#check Reference.uniform_split
#print axioms Reference.uniform_split
#check Reference.uniform_site
#print axioms Reference.uniform_site
#check Reference.mean_price
#print axioms Reference.mean_price
#check Reference.exp_price
#print axioms Reference.exp_price
#check Reference.exp_bill
#print axioms Reference.exp_bill
#check Reference.Turn.imbalance
#print axioms Reference.Turn.imbalance
#check Reference.Binary.matching
#print axioms Reference.Binary.matching
#check Reference.Switch.coupling
#print axioms Reference.Switch.coupling
#check Reference.Switch.bill
#print axioms Reference.Switch.bill
#check Reference.Switch.moment
#print axioms Reference.Switch.moment
#check Reference.replay
#print axioms Reference.replay
#check Reference.two_template
#print axioms Reference.two_template
#check Reference.split_sum
#print axioms Reference.split_sum
#check Reference.two_order
#print axioms Reference.two_order
#check Reference.two_layers
#print axioms Reference.two_layers
#check Reference.paired_order
#print axioms Reference.paired_order
#check Reference.one_layer
#print axioms Reference.one_layer
#check MarkedParity.band
#print axioms MarkedParity.band
#check MarkedParity.lower
#print axioms MarkedParity.lower
#check SignTail.large
#print axioms SignTail.large
#check MarkedParity.witness
#print axioms MarkedParity.witness
#check Moments.lower
#print axioms Moments.lower
#check Moments.upper
#print axioms Moments.upper
#check Settings.endpoint_bias
#print axioms Settings.endpoint_bias
#check Settings.group_step
#print axioms Settings.group_step
#check Settings.rare_sites
#print axioms Settings.rare_sites
#check Exposure.step
#print axioms Exposure.step
#check Exposure.split_mgf
#print axioms Exposure.split_mgf
#check VectorSplit.mean
#print axioms VectorSplit.mean
#check VectorSplit.moment
#print axioms VectorSplit.moment
#check Settings.variation_moment
#print axioms Settings.variation_moment
#check Reference.Switch.setting_gap
#print axioms Reference.Switch.setting_gap
#check Reference.Switch.setting_coupling
#print axioms Reference.Switch.setting_coupling
#check Reference.conditional_power
#print axioms Reference.conditional_power
#check Reference.Switch.setting_moment
#print axioms Reference.Switch.setting_moment
#check Transport.Flow.transfer
#print axioms Transport.Flow.transfer
#check Reference.Switch.Packet.flow
#print axioms Reference.Switch.Packet.flow
#check Reference.Switch.Packet.failure
#print axioms Reference.Switch.Packet.failure
#check Reference.Switch.Packet.transfer
#print axioms Reference.Switch.Packet.transfer
#check Reference.Switch.layer_sum
#print axioms Reference.Switch.layer_sum
#check Reference.Switch.setting_sum
#print axioms Reference.Switch.setting_sum
#check Settings.Buffer.unit
#print axioms Settings.Buffer.unit
#check Settings.Buffer.probability
#print axioms Settings.Buffer.probability
#check Settings.Buffer.launch
#print axioms Settings.Buffer.launch
#check Settings.Buffer.balanced_launch
#print axioms Settings.Buffer.balanced_launch
#check Segment.trans
#print axioms Segment.trans
#check Segment.lift
#print axioms Segment.lift
#check Segment.ambient
#print axioms Segment.ambient
#check Segment.packet
#print axioms Segment.packet
#check Segment.fallback
#print axioms Segment.fallback
#check Segment.finish
#print axioms Segment.finish
#check Reference.Switch.Next.agree
#print axioms Reference.Switch.Next.agree
#check Reference.Switch.Packet.success
#print axioms Reference.Switch.Packet.success
#check Reference.Switch.Packet.failure_route
#print axioms Reference.Switch.Packet.failure_route
#check Segment.credit_le
#print axioms Segment.credit_le
#check Segment.earn
#print axioms Segment.earn
#check Reference.Switch.Packet.credit_transfer
#print axioms Reference.Switch.Packet.credit_transfer
#check Reference.Switch.Schedule.bill
#print axioms Reference.Switch.Schedule.bill
#check Reference.Switch.Schedule.moment
#print axioms Reference.Switch.Schedule.moment
#check Reference.ActiveOrder.exists_order
#print axioms Reference.ActiveOrder.exists_order
#check Reference.ActiveOrder.upper_price
#print axioms Reference.ActiveOrder.upper_price
#check Reference.ActiveOrder.lower_price
#print axioms Reference.ActiveOrder.lower_price
#check Reference.ActiveOrder.chain
#print axioms Reference.ActiveOrder.chain
#check Reference.ActiveOrder.first
#print axioms Reference.ActiveOrder.first
#check Reference.ActiveOrder.last
#print axioms Reference.ActiveOrder.last
#check Reference.ActiveOrder.packet_price
#print axioms Reference.ActiveOrder.packet_price
#check Reference.Cuts.exists_cuts
#print axioms Reference.Cuts.exists_cuts
#check Reference.Cuts.length
#print axioms Reference.Cuts.length
#check Reference.Cuts.price
#print axioms Reference.Cuts.price
#check Reference.Bank.schedule
#print axioms Reference.Bank.schedule
#check Reference.Bank.bill
#print axioms Reference.Bank.bill
#check Reference.Bank.moment
#print axioms Reference.Bank.moment
#check Reference.conditional_shift
#print axioms Reference.conditional_shift
#check Reference.layout_moment
#print axioms Reference.layout_moment
#check Reference.LaunchSite.event
#print axioms Reference.LaunchSite.event
#check Reference.LaunchSite.price
#print axioms Reference.LaunchSite.price
#check Reference.Bank.launches
#print axioms Reference.Bank.launches
#check Reference.Bank.cost_moment
#print axioms Reference.Bank.cost_moment
#check Reference.Bank.pointwise
#print axioms Reference.Bank.pointwise
#check Reference.packet_bound
#print axioms Reference.packet_bound
#check Reference.PacketScale.slots
#print axioms Reference.PacketScale.slots
#check Reference.PacketScale.optimize
#print axioms Reference.PacketScale.optimize
#check Growing.sixth
#print axioms Growing.sixth
#check Growing.free
#print axioms Growing.free
#check Growing.inside
#print axioms Growing.inside
#check Growing.inner_band
#print axioms Growing.inner_band
#check Growing.transfer
#print axioms Growing.transfer
#check Growing.all_layers
#print axioms Growing.all_layers
#check Growing.tail_pos
#print axioms Growing.tail_pos
#check Growing.exceptional
#print axioms Growing.exceptional
#check Growing.best_start
#print axioms Growing.best_start
#check Growing.majority_upper
#print axioms Growing.majority_upper
#check Growing.leading_term
#print axioms Growing.leading_term
#check Split.factorial_atom
#print axioms Split.factorial_atom
#check Split.sharp_mean
#print axioms Split.sharp_mean
#check Split.sharp_sum
#print axioms Split.sharp_sum
#check Split.rounding_sum
#print axioms Split.rounding_sum
#check Reference.paired_bill
#print axioms Reference.paired_bill
#check Reference.half_turn
#print axioms Reference.half_turn
#check Reference.one_mean
#print axioms Reference.one_mean
#check Reference.credit_pair
#print axioms Reference.credit_pair
#check Reference.linear_turn
#print axioms Reference.linear_turn
#check Reference.two_mean
#print axioms Reference.two_mean
