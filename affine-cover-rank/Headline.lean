import Headlines
import Codimension
import FirstCommunication
import CoordinateRank
import LinearPieces
import RatioHeadline
import LinearCommunication
import ListNowhere
import ResidualOverlap
import WidthOne
import BlockParity
import Quarter
import MereCover
import SmallFloor
import Punctured
import LogCommunication
import WeightedPower
import MaskEntropy
import PeelTail
import Incidence
import EntropyHeadlines
import EntropyGeneral
import SpectralTail
import Spectrum
import Padding
import PaddingEntropy
import PaddingClass
import DimTen
import DimEleven
import DimTwelve
import RowCode
import RenyiEntropy
import RenyiPacket

/-! # Headline statements of the paper

One `#check` (which prints the full statement) and one `#print axioms` per
numbered result. Only `propext`, `Classical.choice` and `Quot.sound` appear. -/

-- Theorem 1
#check @AffineCoverRank.Flats.count_rank
#print axioms AffineCoverRank.Flats.count_rank

-- Theorem 2
#check @AffineCoverRank.Flats.codimension_rank
#print axioms AffineCoverRank.Flats.codimension_rank

-- Direct codimension bound (1.3)
#check @AffineCoverRank.Flats.codimension_direct
#print axioms AffineCoverRank.Flats.codimension_direct

-- Corollary 1
#check @AffineCoverRank.Flats.first_communication
#print axioms AffineCoverRank.Flats.first_communication

-- Theorem 3
#check @AffineCoverRank.Flats.coordinate_rank
#print axioms AffineCoverRank.Flats.coordinate_rank

-- Theorem 4
#check @AffineCoverRank.Flats.strong_rank
#print axioms AffineCoverRank.Flats.strong_rank

-- Theorem 4' (headline: L <= C log(2+s/L) log(2sr))
#check @AffineCoverRank.Flats.ratio_rank
#print axioms AffineCoverRank.Flats.ratio_rank

-- Corollary 2(a)
#check @AffineCoverRank.Flats.linear_pieces
#print axioms AffineCoverRank.Flats.linear_pieces

-- Corollary 2(b) (communication)
#check @AffineCoverRank.Flats.linear_communication
#print axioms AffineCoverRank.Flats.linear_communication

-- Corollary 2(c)
#check @AffineCoverRank.Flats.full_support_rank
#print axioms AffineCoverRank.Flats.full_support_rank

-- Theorem 5, general P
#check @AffineCoverRank.Flats.list_bound
#print axioms AffineCoverRank.Flats.list_bound

-- Theorem 5, nowhere-zero clause
#check @AffineCoverRank.Flats.list_bound_nowhere
#print axioms AffineCoverRank.Flats.list_bound_nowhere

-- Theorem 5'
#check @AffineCoverRank.Flats.residual_overlap
#print axioms AffineCoverRank.Flats.residual_overlap

-- Theorem 5''
#check @AffineCoverRank.width_one
#print axioms AffineCoverRank.width_one

-- Theorem 5'' sharpness
#check @AffineCoverRank.width_one_sharp
#print axioms AffineCoverRank.width_one_sharp

-- Corollary (shared auxiliary input)
#check @AffineCoverRank.BlockParity.primary
#print axioms AffineCoverRank.BlockParity.primary

-- Corollary (shared auxiliary input), full support
#check @AffineCoverRank.BlockParity.gluing
#print axioms AffineCoverRank.BlockParity.gluing

-- Theorem (quarter bound)
#check @AffineCoverRank.Quarter.even_three
#print axioms AffineCoverRank.Quarter.even_three

-- Theorem 5''' (plain flat-cover bound)
#check @AffineCoverRank.Flats.affine_cover
#print axioms AffineCoverRank.Flats.affine_cover

-- Theorem 5''' for parity tests
#check @AffineCoverRank.Flats.parity_cover
#print axioms AffineCoverRank.Flats.parity_cover

-- Corollary (small floors)
#check @AffineCoverRank.Flats.small_floor_product
#print axioms AffineCoverRank.Flats.small_floor_product

-- Counterexample (punctured cubes)
#check @AffineCoverRank.Flats.puncture_all
#print axioms AffineCoverRank.Flats.puncture_all

-- Theorem 6
#check @AffineCoverRank.Flats.single_log
#print axioms AffineCoverRank.Flats.single_log

-- Theorem 6, consequence
#check @AffineCoverRank.Flats.polynomial_pieces
#print axioms AffineCoverRank.Flats.polynomial_pieces

-- Corollary 3
#check @AffineCoverRank.Flats.polynomial_communication
#print axioms AffineCoverRank.Flats.polynomial_communication

-- Corollary 3, codimension case
#check @AffineCoverRank.Flats.codimension_communication
#print axioms AffineCoverRank.Flats.codimension_communication

-- Theorem 7 (stronger form)
#check @AffineCoverRank.Flats.weighted_power
#print axioms AffineCoverRank.Flats.weighted_power

-- Proposition (greedy peeling), entropy at fixed coverage
#check @AffineCoverRank.Peeling.mask_entropy
#print axioms AffineCoverRank.Peeling.mask_entropy

-- Proposition (greedy peeling), width form
#check @AffineCoverRank.Peeling.width_entropy
#print axioms AffineCoverRank.Peeling.width_entropy

-- Proposition (greedy peeling), rearranged tail
#check @AffineCoverRank.Peeling.peel_tail_rearranged
#print axioms AffineCoverRank.Peeling.peel_tail_rearranged

-- Proposition (greedy peeling), rearranged tail, width form
#check @AffineCoverRank.Peeling.width_tail_rearranged
#print axioms AffineCoverRank.Peeling.width_tail_rearranged

-- Spectral incidence identity
#check @AffineCoverRank.Incidence.identity
#print axioms AffineCoverRank.Incidence.identity

-- Theorem 8
#check @AffineCoverRank.Flats.spectral_piece_bounds
#print axioms AffineCoverRank.Flats.spectral_piece_bounds

-- Corollary 4
#check @AffineCoverRank.Flats.spectral_rank_powers
#print axioms AffineCoverRank.Flats.spectral_rank_powers

-- Corollaries 4(c), 5(b) (communication)
#check @AffineCoverRank.Flats.spectral_communication
#print axioms AffineCoverRank.Flats.spectral_communication

-- Proposition 1 (general entropy form)
#check @AffineCoverRank.Flats.entropy_general
#print axioms AffineCoverRank.Flats.entropy_general

-- Lemma 24
#check @AffineCoverRank.tail_rank
#print axioms AffineCoverRank.tail_rank

-- Theorem 9
#check @AffineCoverRank.spectral_entropy_rank
#print axioms AffineCoverRank.spectral_entropy_rank

-- Corollary 5(a)
#check @AffineCoverRank.spectral_support_power
#print axioms AffineCoverRank.spectral_support_power

-- Proposition 2(b)
#check @AffineCoverRank.Padding.pad_rank
#print axioms AffineCoverRank.Padding.pad_rank

-- Proposition 2(d)
#check @AffineCoverRank.Padding.pad_entropy
#print axioms AffineCoverRank.Padding.pad_entropy

-- Proposition 2, consequence
#check @AffineCoverRank.Padding.padding_consequence
#print axioms AffineCoverRank.Padding.padding_consequence

-- Proposition 2, consequence for s <= C L^B
#check @AffineCoverRank.Padding.padding_polynomial_pieces
#print axioms AffineCoverRank.Padding.padding_polynomial_pieces

-- Theorem 10
#check @AffineCoverRank.Dim.theorem_ten
#print axioms AffineCoverRank.Dim.theorem_ten

-- Theorem 11
#check @AffineCoverRank.Dim.theorem_eleven
#print axioms AffineCoverRank.Dim.theorem_eleven

-- Theorem 12, second bound (encoding rows)
#check @AffineCoverRank.RowCode.encoding_rows
#print axioms AffineCoverRank.RowCode.encoding_rows

-- Theorem 12 (headline: Walsh dimension O_delta(sqrt r log^2(2r)) with explicit constants)
#check @AffineCoverRank.Dim.theorem_twelve
#print axioms AffineCoverRank.Dim.theorem_twelve

-- Theorem 13 (headline: Renyi entropy of affine pullbacks)
#check @AffineCoverRank.Renyi.renyi_affine_pullbacks
#print axioms AffineCoverRank.Renyi.renyi_affine_pullbacks

-- Theorem 13, frequency packet
#check @AffineCoverRank.Renyi.renyi_packet
#print axioms AffineCoverRank.Renyi.renyi_packet
