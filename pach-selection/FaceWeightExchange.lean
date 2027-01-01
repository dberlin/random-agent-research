module

public import PlackettSimplex

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def removal (a b : ℝ) (I : Finset ι) (i : ι) :=
  (∑ l ∈ I, F.H l i) + (a+b)*F.y i - b*F.Y I

def loss (a b : ℝ) (I : Finset ι) := ∑ i ∈ I, F.w i * F.removal a b I i

lemma removal_eq {I : Finset ι} {i : ι} (hi : i ∈ I) (a b : ℝ) :
    F.removal a b I i = F.score a I - F.score (a+b) (I.erase i) := by
  have h := F.score_insert (I.erase i) i (notMem_erase _ _) a (b-1)
  rw [insert_erase hi,show a+1+(b-1) = a+b by ring] at h
  unfold removal
  rw [h,← sum_erase_add I (fun l => F.H l i) hi,show F.H i i = 0 by simp [H]]
  unfold Y
  rw [← sum_erase_add I F.y hi]
  ring

lemma loss_eq (I : Finset ι) (a b : ℝ) :
    F.loss a b I = F.internal I + (a+b)*F.V I - b*F.W I*F.Y I := by
  unfold loss internal removal
  rw [show (∑ i ∈ I, ∑ j ∈ I, F.w j * F.H i j) =
    (∑ j ∈ I, ∑ i ∈ I, F.w j * F.H i j) from sum_comm]
  have he (i : ι) : F.w i * ((∑ l ∈ I, F.H l i) + (a+b)*F.y i - b*F.Y I) =
      (∑ l ∈ I, F.w i * F.H l i) + (a+b)*(F.w i*F.y i) - b*F.w i*F.Y I := by
    rw [← mul_sum]; ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,V,W]

lemma sum_removal (I : Finset ι) (a b : ℝ) :
    (∑ i ∈ I, F.removal a b I i) = 2*F.score a I - (a+b*(I.card-1:ℝ))*F.Y I := by
  simp only [removal,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,score,S,Y]
  rw [show (∑ i ∈ I, ∑ l ∈ I, F.H l i) = (∑ l ∈ I, ∑ i ∈ I, F.H l i) from sum_comm]
  ring

/-- Weighted extension at the next size, keeping the signed contribution
of the removed stars instead of replacing it by an absolute cost. -/
lemma extension_gain (I : Finset ι) (a b : ℝ) :
    (∑ j ∈ Iᶜ, F.w j * (F.score (a-b) (insert j I) - F.score a I)) =
      -(b-1)*F.Y I - F.loss a b I + 2*b*F.V I + (a-b)*F.V univ := by
  have h := F.average_identity I (a-b) (b-1)
  rw [show a-b+1+(b-1) = a by ring] at h
  rw [h,F.loss_eq]
  ring

lemma swap_difference {I : Finset ι} {i j : ι} (hi : i ∈ I) (hj : j ∉ I) (a b : ℝ) :
    F.score a (insert j (I.erase i)) - F.score (a+b) (I.erase i) =
      F.score a (insert j I) - F.score (a+b) I - F.H i j + b*F.y i := by
  have he := F.score_insert (I.erase i) j (fun h => hj (mem_erase.mp h).2) a (b-1)
  rw [show a+1+(b-1) = a+b by ring] at he
  have he' := F.score_insert I j hj a (b-1)
  rw [show a+1+(b-1) = a+b by ring] at he'
  rw [he,he',← sum_erase_add I (fun l => F.H l j) hi]
  unfold Y
  rw [← sum_erase_add I F.y hi]
  ring

/-- The exchange inequality at a fixed-cardinality maximum. No norm
hypothesis and no sign restriction enter this calculation. -/
theorem removal_bound {I : Finset ι} {i : ι} (hi : i ∈ I) (a b : ℝ)
    (hm : ∀ J : Finset ι, J.card = I.card → F.score a J ≤ F.score a I) :
    -(b-1)*(F.Y I-F.y i) - b*F.W I*F.y i - F.loss a b I + b*F.V I + a*F.V univ +
      (∑ l ∈ I, F.w l*F.H i l) ≤ (1-F.W I)*F.removal a b I i := by
  have he (j : ι) (hj : j ∈ Iᶜ) :
      F.w j * (F.score a (insert j I) - F.score (a+b) I) - F.w j * F.H i j + F.w j * (b*F.y i) ≤
        F.w j * F.removal a b I i := by
    have hj' := mem_compl.mp hj
    have hc : (insert j (I.erase i)).card = I.card := by
      rw [card_insert_of_notMem (fun h => hj' (mem_erase.mp h).2),card_erase_of_mem hi]
      have := card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
      omega
    rw [← mul_sub,← mul_add,← F.swap_difference hi hj',F.removal_eq hi]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hm _ hc) le_rfl) (F.pos j).le
  have he' := sum_le_sum he
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,cut I F.w,F.mass,
    cut I (fun j => F.w j*F.H i j),F.row_full] at he'
  have ha := F.average_identity I a (b-1)
  rw [show a+1+(b-1) = a+b by ring] at ha
  rw [ha] at he'
  rw [F.loss_eq]
  unfold W at *
  linarith only [he']

end PachSelection.FacetWeights
