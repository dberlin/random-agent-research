import Headline
import Uniform
import Separation
import GroupsPerm
import Composition
import Sharp
import GroupsSharp
import ThreeLayer
import PrimePower
import MinimalSimple
import OutputGate
import Switching
import Corollary17
import Prop16a
import PermOrders
import Remarks
import SenderBasis

/-!
# Axiom check for the headline theorems

One place that imports every part of the development and prints the axioms of the theorems
named in the paper's section "Lean formalization".  Only `propext`, `Classical.choice` and
`Quot.sound` may appear.
-/

-- Theorems 1, 2, Corollary 3
#print axioms DepthThree.headline
#print axioms DepthThree.headline_local_uniform
#print axioms DepthThree.headline_local
#print axioms DepthThree.headline_hom
-- Theorem 4 and Proposition 10
#print axioms DepthThree.separation
#print axioms DepthThree.three_layer_bound
-- Lemma 11 and Theorem 12
#print axioms DepthThree.Switching.switching_lemma'
#print axioms DepthThree.Switching.theorem12
#print axioms DepthThree.Switching.theorem12_ceil
-- Theorem 13, Corollary 14, Theorem 15
#print axioms DepthThree.hard_of_goodClass
#print axioms DepthThree.Hard.of_normalClosure
#print axioms DepthThree.Hard.of_solvable_kernel
#print axioms DepthThree.Hard.of_extension
#print axioms DepthThree.headline_alternating
#print axioms DepthThree.headline_perm
#print axioms DepthThree.Hard.of_compositionFactors
-- Corollary 17 (conditional on the label classes of the minimal simple groups)
#print axioms DepthThree.exists_minimalSimple_section
#print axioms DepthThree.corollary17
#print axioms DepthThree.hasLabelClass_psl2
#print axioms DepthThree.hasLabelClass_psl33
#print axioms DepthThree.hasLabelClass_of_suzukiFacts
-- Proposition 16(a) and the remarks
#print axioms DepthThree.proposition16_a
#print axioms DepthThree.card_M11
#print axioms DepthThree.card_PSU33
#print axioms DepthThree.card_Sz8
#print axioms DepthThree.M11_sharply_four_transitive
#print axioms DepthThree.nonzeroSet_is_box_compl
#print axioms DepthThree.zero_one_mod_six_no_poly
#print axioms DepthThree.Switching.theorem12_asymptotic
-- Proposition 18
#print axioms DepthThree.prime_power_word
#print axioms DepthThree.prime_power_block
-- Section 7, other output gates
#print axioms DepthThree.engineP
#print axioms DepthThree.headline_outP
#print axioms DepthThree.headline_outP_uniform
#print axioms DepthThree.headline_outSet
#print axioms DepthThree.headline_box
#print axioms DepthThree.headline_mod_divisor
-- Theorem 20 and Corollary 21
#print axioms DepthThree.headline_sharp
#print axioms DepthThree.hardE_sharp_of_factors
-- The deeper-circuit argument
#print axioms DepthThree.Sender.Chronology.Funding.Normalization.fixed_depth
#print axioms DepthThree.Sender.Chronology.Funding.Normalization.Basis.Network.fixed_depth
