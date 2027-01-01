module

public import FaceClippedDiscard
public import FaceClippedTrial

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open GramLift GramLift.Rounding Orthant Finset Matrix
variable {n q : ℕ} {F : FacetWeights n} (C : Clipped F q)
local notation "ι" => Fin (n+2)

def lengths (J : Finset ι) := C.a+C.step (bits J)

lemma heavy_length {i : ι} (hi : i ∈ C.heavy) (J : Finset ι) : C.lengths J i = C.a i := by
  simp [lengths,step,light,hi]

lemma light_length {i : ι} (hi : i ∈ C.light) (J : Finset ι) : C.lengths J i = bits J i := by
  rw [lengths,Pi.add_apply,step,ite_eq_left hi]; ring

lemma selected_length {J : Finset ι} (hj : J ⊆ C.light) (i : ↥(C.heavy ∪ J)) :
    1 ≤ restrictTo (C.heavy ∪ J) (C.lengths J) i := by
  unfold restrictTo
  rcases mem_union.mp i.property with h|h
  · rw [C.heavy_length h]; exact (C.mem_heavy _).mp h
  rw [C.light_length (hj h),bits,ite_eq_left h]

lemma length_square {J : Finset ι} (hj : J ⊆ C.light) :
    (∑ i ∈ C.heavy ∪ J, C.lengths J i^2) =
      ((C.heavy ∪ J).card:ℝ)+(∑ i ∈ C.heavy, (C.a i^2-1)) := by
  have hdis : Disjoint C.heavy J := disjoint_left.mpr fun i hi h => (mem_compl.mp (hj h)) hi
  have he (i : ι) (hi : i ∈ J) : C.lengths J i^2 = 1 := by rw [C.light_length (hj hi),bits,ite_eq_left hi,one_pow]
  rw [sum_union hdis,card_union_of_disjoint hdis,Nat.cast_add,sum_congr rfl he,
    sum_congr rfl (fun i hi => congrArg (fun x => x^2) (C.heavy_length hi J))]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  ring

lemma cov_energy (F : FacetWeights n) (I : Finset ι) (v : ι → ℝ) (hs : ∀ i ∉ I, v i = 0) :
    restrictTo I v ⬝ᵥ block I F.covariance *ᵥ restrictTo I v = (∑ i ∈ I, v i^2)-form F v v := by
  have he : form F v v = bilinear (blockOf F.signedEntry I) (restrictTo I v) (restrictTo I v) := by
    have ht : liftTo I (restrictTo I v) = v := by
      funext i
      by_cases hi : i ∈ I
      · rw [lift_in _ _ _ hi]; rfl
      rw [lift_out _ _ _ hi,hs i hi]
    rw [← lift_form,ht]; rfl
  rw [he,← sum_coe_sort (s := I)]
  simp only [bilinear,Matrix.mulVec,dotProduct,restrictTo,mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hdiag : v i.val^2 = ∑ j : ↥I, if i = j then v i.val^2 else 0 := by simp
  rw [hdiag,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [block,blockOf,Matrix.of_apply,covariance,signedEntry,Subtype.val_inj]
  split
  · subst j; ring
  ring

lemma saving_block {J : Finset ι} (hj : J ⊆ C.light) :
    let I := C.heavy ∪ J
    let t := restrictTo I (C.lengths J)
    (I.card:ℝ)-t ⬝ᵥ block I F.covariance *ᵥ t = C.saving (bits J) := by
  have hs (i : ι) (hi : i ∉ C.heavy ∪ J) : C.lengths J i = 0 := by
    simp only [mem_union,not_or] at hi
    rw [C.light_length (mem_compl.mpr hi.1),bits,ite_eq_right hi.2]
  dsimp only
  rw [cov_energy F _ _ hs,C.length_square hj]
  change _ = form F (C.lengths J) (C.lengths J)-_
  ring

lemma displacement_identity (F : FacetWeights n) (I : Finset ι) :
    (∑ i, ∑ j, (block I F.covariance i j - (1 : Matrix (↥I) (↥I) ℝ) i j)^2) = squares F I := by
  rw [squares_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [block,blockOf,Matrix.of_apply,covariance,signedEntry,Subtype.val_inj,Matrix.one_apply]
  split <;> ring

end PachSelection.FacetWeights.Clipped
