module

public import PachLargeExtension
public import PachDeficitBounds
public import PachAngleMinimum

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant FacetWeights Real Finset
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- The large-pair branch of Theorem 13 at four facets. The comparison is
strict, with an explicit uniform normalized-angle gap. -/
theorem four_large (hP : Plackett ι) (hG : GrunbaumFour) (hN : 140 ≤ n+2)
    (hm : 0.275 ≤ T.weights.M) :
    ∃ J : Finset ι, J.card = 4 ∧ 0.0008 < 8*π*(regularAngle J - T.directionAngle J) := by
  obtain ⟨I,hc,h₃⟩ := T.large_triangle hP (by omega)
  obtain ⟨j,hj,h₄⟩ := T.large_extension hG (by omega) I hc
  have hc' : (insert j I).card = 4 := by rw [card_insert_of_notMem hj,hc]
  refine ⟨insert j I,hc',?_⟩
  rw [T.directionAngle_eq _ (by omega), T.internalAngle_eq]
  have hr := regular_deficit hP hN hc'
  unfold deficit at hr
  linarith only [hr, large_endpoint hm h₃ h₄]

theorem minimum_four_large (hP : Plackett ι) (hG : GrunbaumFour) (hN : 140 ≤ n+2)
    (hm : 0.275 ≤ T.weights.M) :
    T.minimumAngle (q := 4) (by omega) < benchmark (q := 4) (n := n) (by omega) := by
  obtain ⟨I,hc,he⟩ := T.four_large hP hG hN hm
  rw [T.directionAngle_eq _ (by omega)] at he
  rw [benchmark_eq _ hc]
  apply (T.minimum_le _ hc).trans_lt
  exact sub_pos.mp (pos_of_mul_pos_right (lt_trans (by norm_num) he) (by positivity))

end PachSelection.FacetSimplex
