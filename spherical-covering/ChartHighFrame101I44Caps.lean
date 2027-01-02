module

public import ChartHighFrame101I44
public import ChartHighTemplateQuotients

@[expose] public section
namespace SphericalCovering.ChartHighFrame101I44
open ChartHighTemplate ChartHighQuotient ChartGaussian.Moments.Mass.Taylor.JetBall

set_option maxRecDepth 30000 in
theorem caps : card.site = true ∧ card.massOK = true ∧ card.capOK = true ∧ card.psiOK = true := by
  decide +kernel

theorem checked_of_price {order : ℕ} (path : PricePath card.n order card.center) {P Q : Model}
    (hp : P.Fits ((Card.data (Card.affine_of_valid valid) path).input.price.row true))
    (hq : Q.Fits ((Card.data (Card.affine_of_valid valid) path).input.price.row false))
    (hd : card.deltaOK P Q = true)
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (92/5) (94/5) :=
  checked card.psi path (Card.quotients caps.1 caps.2.1 caps.2.2.1 caps.2.2.2 hp hq hd) rows

end SphericalCovering.ChartHighFrame101I44
