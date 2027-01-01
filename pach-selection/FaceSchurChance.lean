module

public import FaceSchurSplit

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open MeasureTheory ProbabilityTheory
variable {κ τ : Type} [Fintype κ] [Fintype τ]

lemma independent_sum_integral (f : (κ ⊕ τ → ℝ) → ℝ) :
    (∫ z, f z ∂iid (κ ⊕ τ)) = ∫ p : (κ → ℝ) × (τ → ℝ), f (Sum.elim p.1 p.2) ∂(iid κ).prod (iid τ) := by
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ τ => gaussianReal 0 1)).symm
  exact (h.integral_comp' f).symm

end PachSelection.Orthant

namespace PachSelection.FacetSimplex
open Orthant Spherical MeasureTheory Finset
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "κ" => Fin (n+1)
local notation "E" => Fin (n+1) → ℝ

theorem schur_probability {I J : Finset ι} (hc : (I ∪ J).card < n+2) (hd : Disjoint I J)
    (hn : ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0) :
    probability (I ∪ J) T.weights.covariance ≤ probability I T.weights.covariance *
      chance J (fun j => T.projected I (T.u j)) := by
  have hi : I.card < n+2 := (card_le_card (show I ⊆ I ∪ J from subset_union_left)).trans_lt hc
  have hg : Spherical.gram T.u = T.weights.covariance := funext fun i => funext fun j => (T.gram i j).symm
  rw [← chance_eq _ (T.gram_positive _ hc) (T.joined_gram hi),← chance_eq _ (T.gram_positive _ hi) hg]
  let v (j : ι) := T.projected I (T.u j)
  let f (z : κ ⊕ κ → ℝ) := Spherical.mask (I ∪ J) (T.joined I) z
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ κ => ProbabilityTheory.gaussianReal 0 1)).symm
  have ht : Integrable (fun p : E × E => f (Sum.elim p.1 p.2)) ((iid κ).prod (iid κ)) :=
    h.integrable_comp_of_integrable (mask_integrable _ _)
  have : IsProbabilityMeasure (iid κ) := by unfold iid; infer_instance
  unfold chance
  rw [independent_sum_integral,← integral_prod_mul]
  refine integral_mono ht ?_ (fun p => T.joined_mask hi hd hn p.1 p.2)
  refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun p => ?_)
  · exact (((mask_measurable I T.u).comp measurable_fst).mul
      ((mask_measurable J v).comp measurable_snd)).aestronglyMeasurable
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mask_le _ _ _)).trans (mask_le _ _ _)

end PachSelection.FacetSimplex
