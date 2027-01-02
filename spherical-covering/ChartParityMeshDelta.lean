module

public import ChartParityMesh
public import ChartParity105I45Data
public import ChartHighTemplateTrim

@[expose] public section
namespace SphericalCovering.ChartParityMesh
open ChartHighTemplate ChartGaussian.Moments.Mass.Taylor ChartPartition ChartParity105I45

/-- Only the rational enclosure checks need to be tabulated. The comparison
proof below uses a symbolic dimension, the paired mesh and any price path. -/
def enclosure (n : ℕ) :=
  let s := card n
  s.site && s.massOK && s.capOK && s.psiOK && Trim.deltaOK s (P n) (Q n)

set_option maxRecDepth 30000 in
theorem enclosed : [103,105].all enclosure = true := by decide +kernel

variable {n order : ℕ}

theorem checked_of_models (hn : n = 103 ∨ n = 105) (path : JetBall.PricePath n order (9/50))
    (hp : (P n).Fits ((JetBall.price path (1/500)).row true))
    (hq : (Q n).Fits ((JetBall.price path (1/500)).row false))
    (rows : ChartShared.Rows n (card n).left (card n).U (card n).δ (costs n).real 0
      (Real.sqrt ((n:ℝ)-2))) : Checked n (edge n 45) (edge n 46) := by
  have e := List.all_eq_true.mp enclosed n (by simpa using hn)
  simp only [enclosure,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨hc,ht⟩,hf⟩,hψ⟩,hd⟩ := e
  refine checked hn (card n).psi path ?_ rows
  exact Trim.quotients (s := card n) (a := Card.affine_of_valid (valid hn))
    (order := order) (path := path) (P := P n) (Q := Q n) hc ht hf hψ hp hq hd

end SphericalCovering.ChartParityMesh
