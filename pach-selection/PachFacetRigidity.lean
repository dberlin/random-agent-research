module

public import PachFacetSimplex

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset FacetWeights

variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Regularity in the vertex metric, without a choice of center or orientation. -/
def Regular : Prop := ∃ r : ℝ, 0 < r ∧ ∀ i j : ι, i ≠ j →
  (T.v i - T.v j) ⬝ᵥ (T.v i - T.v j) = r

lemma regular_of_normals (h : ∀ i j, i ≠ j → T.weights.x i j = s n) : T.Regular := by
  have hs : 0 < s n := by unfold s; positivity
  have hp : 0 < 1 + s n := by positivity
  have hw (i : ι) : T.weight i = (1 - T.weight i) * s n := by
    have he := T.weights.dependence i
    rw [show (∑ j ∈ univ.erase i, T.weights.w j * T.weights.x i j) =
        ∑ j ∈ univ.erase i, T.weights.w j * s n from
      sum_congr rfl fun j hj => by rw [h i j (ne_of_mem_erase hj).symm],
      ← sum_mul, erase_sum, T.weights.mass] at he
    exact he.symm
  have hw' (i : ι) : T.weight i = T.weight 0 := by
    apply mul_right_cancel₀ hp.ne'
    linarith only [hw i, hw 0]
  have hh (i : ι) : T.height i = T.height 0 := by
    apply mul_left_cancel₀ (T.weight_pos i).ne'
    rw [T.weight_height, hw' i, T.weight_height]
  have hu (i j : ι) : T.u i ⬝ᵥ T.u j = if i = j then 1 else -s n := by
    by_cases hij : i = j
    · subst j; simp [T.unit]
    · rw [← T.gram, covariance, ite_eq_right hij, ite_eq_right hij, h i j hij]
  let a := T.height 0 / (1 + s n)
  have ha : 0 < a := div_pos (T.height_pos _) hp
  have hea : a * (1 + s n) = T.height 0 := div_mul_cancel₀ _ hp.ne'
  have hv (i j : ι) : T.v i - T.v j = a • (T.u j - T.u i) := by
    apply sub_eq_zero.mp
    apply T.separates 0
    intro k _
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_sub, T.pairing,
      T.pairing, hu, hu, smul_eq_mul, hh k]
    split_ifs <;> linarith only [hea]
  refine ⟨a^2 * (2 * (1+s n)), by positivity, fun i j hij => ?_⟩
  rw [hv, smul_dotProduct, dotProduct_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    T.unit, T.unit, hu, hu, ite_eq_right hij, ite_eq_right hij.symm, smul_eq_mul, smul_eq_mul]
  ring

lemma nonflat (hn : ¬T.Regular) : ∃ i j, i ≠ j ∧ T.weights.x i j ≠ s n := by
  by_contra! h
  exact hn (T.regular_of_normals h)

end PachSelection.FacetSimplex
