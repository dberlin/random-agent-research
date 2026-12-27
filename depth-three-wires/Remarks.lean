import Mathlib
import Remarks.Boxes
import Remarks.Asymptotic

/-!
# Remarks of the paper

* `Remarks/Boxes.lean`: the remark on output gates for squarefree moduli.  The nonzero set of
  every polynomial over `ZMod m`, `m` squarefree, is the complement of a box
  (`nonzeroSet_is_box_compl`, the converse of `box_poly`), and `{0, 1} ⊆ ZMod 6` is neither a box
  nor the complement of a box (`zero_one_mod_six_not_box`), so no polynomial over `ZMod 6` has it
  or its complement as nonzero set (`zero_one_mod_six_no_poly`).
* `Remarks/Asymptotic.lean`: the remark after Theorem 12.  With `t = ⌈√(log₂ n)⌉`, `S ≤ n ^ c`
  and `D n · log log n / log n → 0`, the bound of Theorem 12 is at least `n ^ (2 - ε)` for all
  large `n` (`remark12_bound`, `theorem12_asymptotic`, `theorem12_asymptotic_const`).
-/

#print axioms DepthThree.nonzeroSet_is_box_compl
#print axioms DepthThree.zero_one_mod_six_not_box
#print axioms DepthThree.zero_one_mod_six_no_poly
#print axioms DepthThree.Switching.remark12_core
#print axioms DepthThree.Switching.remark12_bound
#print axioms DepthThree.Switching.theorem12_asymptotic
#print axioms DepthThree.Switching.theorem12_asymptotic_const
