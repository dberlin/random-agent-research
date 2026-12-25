module
public import Mathlib

@[expose] public section

namespace SliceCore.Block.Rectangular.HilbertSeries

variable {V F : Type} [Fintype V] [Field F]

theorem finiteGraded (d : ℕ) : Module.Finite F (MvPolynomial.homogeneousSubmodule V F d) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg V F d)

noncomputable def dim (I : Ideal (MvPolynomial V F)) (d : ℕ) :=
  Module.finrank F ((MvPolynomial.homogeneousSubmodule V F d).map
    (Ideal.Quotient.mkₐ F I).toLinearMap)

#check dim
#print axioms dim

end SliceCore.Block.Rectangular.HilbertSeries
