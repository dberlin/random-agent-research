module

public import FaceFGAngular
public import FaceCutTransfer

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant.Localization Orthant.NeedleSelection

theorem uniform_gaussian_triple_mean (ι : Type) [DecidableEq ι] : GaussianTripleMean ι :=
  triple_of_planar (uniform_loss (angular_of_sine sine_needles)) ι

theorem uniform_gaussian_triple_cut (ι : Type) [DecidableEq ι] : GaussianTripleCut ι :=
  cut_of_mean (uniform_gaussian_triple_mean ι)

theorem uniform_extension {n : ℕ} (T : FacetSimplex n) (hn : 4 < n+2)
    (I : Finset (Fin (n+2))) (hI : I.card = 3) :
    ∃ j ∉ I, T.weights.angle (insert j I) ≤ 5/9*T.weights.angle I :=
  T.noisy_cut_bridge hn (uniform_gaussian_triple_cut _) I hI

end PachSelection.FacetSimplex
