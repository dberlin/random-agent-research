import PSL2.Basic
import PSL2.Odd
import PSL2.Even

/-!
# Proposition 16(b): `PSL(2,q)` has a label class

* `DepthThree.hasLabelClass_psl2_even`: characteristic two, `q ≥ 4`; no hypothesis.
* `DepthThree.hasLabelClass_psl2_odd`: odd characteristic, `q ≥ 17`; the only hypothesis is the
  Hasse bound `DepthThree.HasseBoundCubic` for the curves `y² = a x (x² + b x + c)`.

The trace triples of Macbeath's theorem that the proof uses are constructed here
(`DepthThree.PSL2.exists_tr_triple` and explicit matrices in characteristic two), so that theorem
is not a hypothesis.
-/

#print axioms DepthThree.hasLabelClass_psl2_even
#print axioms DepthThree.hasLabelClass_psl2_odd
