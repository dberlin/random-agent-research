module

public import FaceSchurCompletion
public import FaceRegularLower

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Finset Orthant FacetWeights
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma small_completion (hqn : q ≤ n) (hq : q ≤ 3) : T.minimumAngle hqn ≤ benchmark hqn := by
  by_cases h : q = 3
  · subst q
    by_cases hr : T.Regular
    · exact (T.minimum_regular hqn hr).le
    exact (T.minimum_three_strict (plackett _) hqn hr).le
  obtain ⟨i,j,hij,he⟩ := edge_attained T.weights.x
  have hh : q ≤ ({i,j} : Finset ι).card := by rw [card_pair hij]; omega
  obtain ⟨I,hi,hc⟩ := exists_subset_card_eq hh
  refine (T.minimum_le hqn hc).trans ?_
  rw [benchmark_eq hqn hc,T.internalAngle_eq,regularAngle]
  have ht : I.card < n+2 := by omega
  refine probability_mono (plackett _) (T.gram_positive I ht) (regular_positive ht) (by simp [covariance,regular]) ?_
  have hm : s n ≤ T.weights.x i j := T.weights.s_le.trans_eq he.symm
  intro k hk l hl
  have hk' := hi hk
  have hl' := hi hl
  simp only [mem_insert,mem_singleton] at hk' hl'
  rcases hk' with hk'|hk' <;> rcases hl' with hl'|hl' <;> subst k l <;>
    simp [covariance,regular,hij,hij.symm,T.weights.symm j i,hm]

lemma completion_ratio (hqn : q ≤ n) (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2)
    (hmin : benchmark hqn ≤ T.minimumAngle hqn) (I : Finset ι) (hi : I.card ≤ q)
    (ih : ∀ U : FacetSimplex (n-I.card), (∀ i j, i ≠ j → U.dihedral i j ≤ π/2) →
      U.minimumAngle (Nat.sub_le_sub_right hqn I.card) ≤ benchmark (Nat.sub_le_sub_right hqn I.card)) :
    exp (-((q:ℝ)/((n:ℝ)+2-q))*I.card) ≤ ratio I T.weights.covariance := by
  obtain ⟨U,hu,h⟩ := T.schur_completion hqn hd I hi
  have hp : 0 ≤ probability I T.weights.covariance :=
    nonneg_of_mul_nonneg_right (ratio_nonneg I T.weights.covariance) (by positivity : 0 < (2:ℝ)^I.card)
  have he := (hmin.trans h).trans (mul_le_mul_of_nonneg_left (ih U hu) hp)
  apply le_of_mul_le_mul_right _ (benchmark_positive (Nat.sub_le_sub_right hqn I.card))
  refine (benchmark_ratio hqn hi).trans ?_
  rw [ratio,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end PachSelection.FacetSimplex
