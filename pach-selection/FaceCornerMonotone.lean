module

public import FaceCornerDerivative

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Finset

def SlopeTest : Prop := ∀ s v : ℝ, s ∈ Set.Icc (0:ℝ) 0.04 → v ∈ Set.Icc (0:ℝ) 1 → slope s v ≤ 0

lemma chart_lower (h : SlopeTest) {s v : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 0.04) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    chart 0.04 v ≤ chart s v := by
  suffices hh : -chart s v ≤ -chart 0.04 v from neg_le_neg_iff.mp hh
  apply endpoint_comparison (f := fun t => -chart t v) hs.2
  intro t ht
  have hh : t ∈ Set.Icc (0:ℝ) 0.04 := ⟨hs.1.trans ht.1,ht.2⟩
  exact ⟨_,neg_nonneg.mpr (h _ _ hh hv),(chart_deriv hh hv).neg⟩

/-- For the endpoint mesh only the single horizontal slice at 1/25 needs
arccosine bounds. The separate slope test is uniform on the rectangle. -/
lemma grid_of_top (h : SlopeTest) {N : ℕ} {m : ℕ → ℝ}
    (hl : ∀ i < N, ∀ v ∈ Set.Icc ((i:ℝ)/N) (((i:ℝ)+1)/N), m i ≤ chart 0.04 v)
    (hs : ∀ j ≤ N, 0 < j → 0 < ∑ i ∈ range j, m i) : Grid N m := by
  refine ⟨?_,hs⟩
  intro i hi s v hs hs' hv
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu : (i:ℝ)+1 ≤ N := by exact_mod_cast (show i+1 ≤ N from hi)
  have hv' : v ∈ Set.Icc (0:ℝ) 1 := ⟨(show (0:ℝ) ≤ (i:ℝ)/N by positivity).trans hv.1,
    hv.2.trans ((div_le_one hp).mpr hu)⟩
  exact (hl i hi v hv).trans (chart_lower h ⟨hs.le,hs'⟩ hv')

end PachSelection.Orthant.Disphenoid
