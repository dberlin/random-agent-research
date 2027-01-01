module

public import FaceSignMean

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset FairSigns
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def quad (b : ℝ) (I : Finset ι) (w : Sample ι) := F.signValue b I (sign w)

lemma quad_eq (b : ℝ) (I : Finset ι) (w : Sample ι) :
    F.quad b I w = (∑ i ∈ I, sign w i * lin I (F.centeredEdge b i) w)/2 := by
  simp only [quad,signValue,lin,mul_sum,mul_assoc]

lemma quad_flip {I : Finset ι} {i : ι} (hi : i ∈ I) (b : ℝ) (w : Sample ι) :
    F.quad b I (FairSigns.flip i w) = F.quad b I w - 2*sign w i * lin I (F.centeredEdge b i) w := by
  have hz : F.centeredEdge b i i = 0 := by simp [centeredEdge]
  have hsign (j : ι) (hj : j ∈ I.erase i) : sign (FairSigns.flip i w) j = sign w j := by
    simp [sign,FairSigns.flip,ne_of_mem_erase hj]
  have hu (v : Sample ι) : F.quad b I v = F.quad b (I.erase i) v +
      sign v i * lin I (F.centeredEdge b i) v := by
    have he := F.signValue_insert (show i ∉ I.erase i from notMem_erase _ _) b (sign v)
    rw [insert_erase hi] at he
    unfold quad lin
    rw [he,← sum_erase_add I (fun j => F.centeredEdge b i j * sign v j) hi,hz,zero_mul,add_zero]
  have he : F.quad b (I.erase i) (FairSigns.flip i w) = F.quad b (I.erase i) w := by
    unfold quad signValue
    exact congrArg (· / 2) (sum_congr rfl fun j hj => sum_congr rfl fun k hk => by
      rw [hsign j hj,hsign k hk])
  rw [hu,hu w,he,sign_flip,lin_flip hi,hz]; ring

lemma quad_expand (I : Finset ι) (b : ℝ) (g : Sample ι → ℝ) :
    mean (fun w => F.quad b I w * g w) =
      (∑ i ∈ I, mean (fun w => sign w i * (lin I (F.centeredEdge b i) w * g w)))/2 := by
  simp only [F.quad_eq,div_mul_eq_mul_div,sum_mul,mul_assoc,mean_div,mean_sum]

lemma quad_centered (I : Finset ι) (b : ℝ) : mean (F.quad b I) = 0 := by
  have h := F.quad_expand I b (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have he (i : ι) (hi : i ∈ I) : mean (fun w => sign w i * lin I (F.centeredEdge b i) w) = 0 := by
    rw [mean_sign_lin hi]; simp [centeredEdge]
  rw [sum_eq_zero he,zero_div]

/-- The two remaining edges at a distinguished sign must be paired. -/
lemma quad_mixed {I : Finset ι} {i : ι} (hi : i ∈ I) (b : ℝ) (a : ι → ℝ) :
    mean (fun w => sign w i * (F.quad b I w * lin I a w)) = ∑ j ∈ I, F.centeredEdge b i j * a j := by
  let d := F.centeredEdge b i
  have hz : d i = 0 := by simp [d,centeredEdge]
  have h := mean_odd i (fun w => sign w i * (F.quad b I w * lin I a w) -
    lin I d w * lin I a w - a i * F.quad b I w) (by
      intro w
      rw [sign_flip,F.quad_flip hi,lin_flip hi a,lin_flip hi d,hz]
      unfold d
      rcases choices w i with h | h <;> rw [h] <;> ring)
  rw [mean_sub,mean_sub,mean_mul (a i),F.quad_centered,mean_lin_pair,mul_zero,sub_zero,
    sub_eq_zero] at h
  exact h

lemma quad_variance (I : Finset ι) (b : ℝ) :
    mean (fun w => F.quad b I w ^ 2) = (∑ i ∈ I, ∑ j ∈ I, F.centeredEdge b i j ^ 2)/2 := by
  simp only [sq]
  rw [F.quad_expand]
  apply congrArg (· / 2)
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_comm (lin I (F.centeredEdge b i) _) (F.quad b I _)]
  exact F.quad_mixed hi b _

/-- The repeated-index correction is nonpositive and can be dropped. -/
lemma quad_mixed_sq {I : Finset ι} {i : ι} (hi : i ∈ I) (b : ℝ) (a : ι → ℝ) :
    mean (fun w => sign w i * (F.quad b I w ^ 2 * lin I a w)) =
      a i * mean (fun w => F.quad b I w ^ 2) +
        2 * mean (fun w => lin I (F.centeredEdge b i) w * (F.quad b I w * lin I a w)) -
        (2*a i) * mean (fun w => lin I (F.centeredEdge b i) w ^ 2) := by
  let d := F.centeredEdge b i
  have hz : d i = 0 := by simp [d,centeredEdge]
  have h := mean_odd i (fun w => sign w i * (F.quad b I w ^ 2 * lin I a w) -
    (a i * F.quad b I w ^ 2 + 2 * (lin I d w * (F.quad b I w * lin I a w)) -
      (2*a i) * lin I d w ^ 2)) (by
      intro w
      rw [sign_flip,F.quad_flip hi,lin_flip hi a,lin_flip hi d,hz]
      unfold d
      rcases choices w i with h | h <;> rw [h] <;> ring)
  rw [mean_sub,mean_sub,mean_add,mean_mul (a i),mean_mul 2,mean_mul (2*a i),sub_eq_zero] at h
  exact h

lemma quad_cube {I : Finset ι} {i : ι} (hi : i ∈ I) (b : ℝ) :
    mean (fun w => sign w i * (lin I (F.centeredEdge b i) w * F.quad b I w ^ 3)) ≤
      3 * mean (fun w => F.quad b I w ^ 2 * lin I (F.centeredEdge b i) w ^ 2) := by
  let d := F.centeredEdge b i
  have hz : d i = 0 := by simp [d,centeredEdge]
  have h := mean_odd i (fun w => sign w i * (lin I d w * F.quad b I w ^ 3) -
    3 * (F.quad b I w ^ 2 * lin I d w ^ 2) + 2 * lin I d w ^ 4) (by
      intro w
      rw [sign_flip,F.quad_flip hi,lin_flip hi d,hz]
      unfold d
      rcases choices w i with h | h <;> rw [h] <;> ring)
  rw [mean_add,mean_sub,mean_mul 3,mean_mul 2] at h
  have hn : 0 ≤ mean (fun w => lin I d w ^ 4) := by
    have hm := mean_mono (f := fun _ : Sample ι => 0) (g := fun w => lin I d w ^ 4)
      (fun w => by positivity)
    rwa [mean_const] at hm
  unfold d at h hn
  linarith only [h,hn]

end PachSelection.FacetWeights
