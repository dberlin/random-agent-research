module

public import FaceSignSavings
public import FaceEdgeBudget

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- The small-weight restricted case gives the quantitative witness for
applying the all-ones section estimate. The edge-square sum is ordered. -/
theorem restricted_small_witness (hw : ∀ i, (q:ℝ)*F.w i ≤ 0.001) (hq : 4 ≤ q)
    (hx : Restricted q 0.0001 F.signedEntry) (hn : ∃ i j : ι, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ (I : Finset ι) (Z : ℝ), I.card = q ∧ 0 < Z ∧ Z/8 ≤ F.S I ∧
      (∑ i ∈ I, ∑ j ∈ I, F.H i j ^ 2) < 0.14*Z := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let m := 0.001/(q:ℝ)
  have hm (i : ι) : F.w i ≤ m := (le_div_iff₀ hq').mpr (by rw [mul_comm]; exact hw i)
  have he : (q:ℝ)*m ≤ 0.001 := le_of_eq (mul_div_cancel₀ _ hq'.ne')
  obtain ⟨I,Z,hi,hz,hS,hy,hs⟩ := F.small_weight_selector hm hq he hn
  refine ⟨I,Z,hi,hz,hS,F.small_weight_savings hm hq he hi hz hy hs ?_⟩
  intro v
  have h := (abs_le.mp (hx I hi.le v)).1
  linarith only [h,show 0 ≤ ∑ i ∈ I, v i ^ 2 by positivity]

end PachSelection.FacetWeights
