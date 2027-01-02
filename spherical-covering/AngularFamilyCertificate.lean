module

public import AngularFamilyDiagonal
public import AngularFamilyDividedReduction
public import AngularFamilyShortSupport
public import AngularFamilyMiddleTransfer
public import AngularFamilyMiddleScalarCheck

/-! A single set of certificates suffices for all parameters in the closed
initial band. Neither the choice of a root nor the choice of a chart
is part of the numerical evidence. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46

open Set (Icc)

theorem inputs_of_certificates {d e : Mid.Powers}
    (diagonal : DiagonalCertificate) (hd : d.length ≤ 54) (he : e.length ≤ 54)
    (hD : Short.mass (Short.residualD d) ≤ 1)
    (hE : Short.mass (Short.residualE e) ≤ 0.14)
    (hc : Mid.Tested 76 100 d e Mid.n Mid.pos Mid.neg) :
    ∀ K ∈ Icc (6:ℝ) 7, AngularInputs 46 K .initial := by
  have fit := Divided.transfer_short hd he (Short.stableD d hD) (Short.stableE e hE)
  exact fun _ hk => diagonal.inputs hk (Mid.controls fit Mid.scalar_check hc hk)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
