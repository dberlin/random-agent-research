module

public import ChartHighWindow101I45To56Data
public import ChartHighTemplateFast

@[expose] public section
namespace SphericalCovering.ChartHighWindow101I45To56
open ChartHighTree ChartHighTemplate
open ChartGaussian.Moments.Mass.Taylor.JetBall ChartGaussian.TestData

set_option maxRecDepth 30000 in
theorem signed : Fast.pass 8 mesh 101 outer mass = true := by decide +kernel

namespace I45

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (94/5) (96/5) := by
  have result := Fast.grouped 8 psi path valid I45.fits signed bounds rows
  rw [show (card.left:ℝ) = 94/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 96/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I45

namespace I46

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (96/5) (98/5) := by
  have result := Fast.grouped 8 psi path valid I46.fits signed bounds rows
  rw [show (card.left:ℝ) = 96/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 98/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I46

namespace I47

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (98/5) (20) := by
  have result := Fast.grouped 8 psi path valid I47.fits signed bounds rows
  rw [show (card.left:ℝ) = 98/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 20 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I47

namespace I48

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (20) (102/5) := by
  have result := Fast.grouped 8 psi path valid I48.fits signed bounds rows
  rw [show (card.left:ℝ) = 20 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 102/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I48

namespace I49

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (102/5) (104/5) := by
  have result := Fast.grouped 8 psi path valid I49.fits signed bounds rows
  rw [show (card.left:ℝ) = 102/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 104/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I49

namespace I50

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (104/5) (106/5) := by
  have result := Fast.grouped 8 psi path valid I50.fits signed bounds rows
  rw [show (card.left:ℝ) = 104/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 106/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I50

namespace I51

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (106/5) (108/5) := by
  have result := Fast.grouped 8 psi path valid I51.fits signed bounds rows
  rw [show (card.left:ℝ) = 106/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 108/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I51

namespace I52

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (108/5) (22) := by
  have result := Fast.grouped 8 psi path valid I52.fits signed bounds rows
  rw [show (card.left:ℝ) = 108/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 22 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I52

namespace I53

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (22) (112/5) := by
  have result := Fast.grouped 8 psi path valid I53.fits signed bounds rows
  rw [show (card.left:ℝ) = 22 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 112/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I53

namespace I54

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (112/5) (114/5) := by
  have result := Fast.grouped 8 psi path valid I54.fits signed bounds rows
  rw [show (card.left:ℝ) = 112/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 114/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I54

namespace I55

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (114/5) (116/5) := by
  have result := Fast.grouped 8 psi path valid I55.fits signed bounds rows
  rw [show (card.left:ℝ) = 114/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 116/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I55

namespace I56

theorem checked (psi : Enclosure) {order : ℕ} (path : PricePath card.n order card.center)
    (bounds : (Card.data (Card.affine_of_valid valid) path).input.Quotients (card.hull psi))
    (rows : ChartShared.Rows card.n card.left card.U card.δ costs.real 0 (Real.sqrt ((card.n:ℝ)-2))) :
    ChartPartition.Checked 101 (116/5) (118/5) := by
  have result := Fast.grouped 8 psi path valid I56.fits signed bounds rows
  rw [show (card.left:ℝ) = 116/5 by norm_num [Card.left,Card.mid,Card.width,card],
    show (card.right:ℝ) = 118/5 by norm_num [Card.right,Card.mid,Card.width,card]] at result
  exact result

end I56

end SphericalCovering.ChartHighWindow101I45To56
