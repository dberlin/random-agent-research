module

public import FaceTiltShift

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Finset Real Matrix Spherical ChiThree
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

lemma ratio_tilt (ha : Positive I A) (hd : ∀ i ∈ I, A i i = 1)
    (hn : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j ≤ 0) (v : ↥I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ratio I A ≤ exp (quad (block I A) v/2+Orthant.ChiThree.slope*(∑ i, (block I A *ᵥ v) i)) := by
  let m := block I A *ᵥ v
  have h : (∏ i, success (m i)) ≤ ∏ i, exp (Orthant.ChiThree.slope*m i)/2 :=
    prod_le_prod₀ (fun _ _ => (success_pos _).le) (fun i _ => success_support (m i))
  rw [prod_div_distrib,← exp_sum,← mul_sum,prod_const,card_univ,Fintype.card_coe] at h
  refine (mul_le_mul_of_nonneg_left ((tilt_to_product ha hd hn v hv).trans
    (mul_le_mul_of_nonneg_left h (exp_pos _).le)) (by positivity : 0 ≤ (2:ℝ)^I.card)).trans_eq ?_
  rw [exp_add,mul_left_comm,mul_div_cancel₀ _ (by positivity)]

end PachSelection.Orthant.Flux

namespace PachSelection.FacetWeights
open Finset Real Matrix Orthant Orthant.Flux Orthant.ChiThree GramLift.Layer
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma column_sum (I : Finset ι) (i : ↥I) :
    (∑ j, block I F.covariance j i) = 1-GramLift.Layer.row F.signedEntry I i.val := by
  rw [GramLift.Layer.row,← sum_coe_sort (s := I)]
  have he : (1:ℝ) = ∑ j : ↥I, if i = j then (1:ℝ) else 0 := by simp
  rw [he,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [block,Matrix.of_apply,covariance,signedEntry,Subtype.val_inj,
    F.symm j.val i.val,eq_comm (a := j) (b := i)]
  split <;> ring

lemma tilt_energy (I : Finset ι) (hn : ∀ i j, i ≠ j → 0 ≤ F.x i j) (v : ↥I → ℝ)
    (hv : ∀ i, 0 ≤ v i) : quad (block I F.covariance) v ≤ ∑ i, v i^2 := by
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (hv i)
  have he : v i = ∑ j, if i = j then v j else 0 := by simp
  refine le_trans ?_ he.ge
  refine sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [block,covariance]
  simp only [block,Matrix.of_apply,covariance,Subtype.val_inj,ite_eq_right h]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hn _ _ (fun he => h (Subtype.ext he)))) (hv j)

lemma tilt_payment (d : ℝ) :
    (Orthant.ChiThree.slope*max (d-1) 0)^2/2+Orthant.ChiThree.slope*((1-d)*(Orthant.ChiThree.slope*max (d-1) 0)) = -(max (d-1) 0)^2/π := by
  rcases le_total 1 d with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    calc
      _ = -Orthant.ChiThree.slope^2*(d-1)^2/2 := by ring
      _ = _ := by rw [slope_sq]; ring
  rw [max_eq_right (sub_nonpos.mpr h)]; ring

theorem ratio_excess_upper {I : Finset ι} (ha : Positive I F.covariance)
    (hn : ∀ i j, i ≠ j → 0 ≤ F.x i j) :
    ratio I F.covariance ≤ exp (-GramLift.Layer.energy I (excess (GramLift.Layer.row F.signedEntry I))/π) := by
  let d := GramLift.Layer.row F.signedEntry I
  let v (i : ↥I) := Orthant.ChiThree.slope*excess d i.val
  have hv (i : ↥I) : 0 ≤ v i := mul_nonneg slope_pos.le (le_max_right _ _)
  have hu := ratio_tilt ha (by simp [covariance]) (fun i _ j _ h => by simp [covariance,h,hn i j h]) v hv
  refine hu.trans (exp_le_exp.mpr ?_)
  have he : (∑ i, (block I F.covariance *ᵥ v) i) = ∑ j, (1-d j.val)*v j := by
    simp only [Matrix.mulVec,dotProduct]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul,F.column_sum]
  rw [he]
  refine le_trans (add_le_add (div_le_div_of_nonneg_right (F.tilt_energy I hn v hv) (by norm_num)) le_rfl) ?_
  rw [GramLift.Layer.energy,← sum_coe_sort (s := I),Finset.sum_div,mul_sum,← sum_add_distrib,
    ← sum_neg_distrib,Finset.sum_div]
  exact le_of_eq (sum_congr rfl fun i _ => tilt_payment (d i.val))

lemma excess_row_test {I : Finset ι} (ha : Positive I F.covariance)
    (hn : ∀ i j, i ≠ j → 0 ≤ F.x i j) {η : ℝ} (hr : exp (-η*I.card) ≤ ratio I F.covariance) :
    GramLift.Layer.energy I (excess (GramLift.Layer.row F.signedEntry I)) ≤ π*η*I.card := by
  have hh := (le_div_iff₀ pi_pos).mp (exp_le_exp.mp (hr.trans (F.ratio_excess_upper ha hn)))
  linarith only [hh]

end PachSelection.FacetWeights
