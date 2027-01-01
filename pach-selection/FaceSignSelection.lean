module

public import FaceWeightExchange

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def centeredEdge (b : ℝ) (i j : ι) := if i = j then 0 else F.H i j - b*(F.y i+F.y j)

def signValue (b : ℝ) (I : Finset ι) (v : ι → ℝ) :=
  (∑ i ∈ I, ∑ j ∈ I, v i * F.centeredEdge b i j * v j)/2

lemma centeredEdge_symm (b : ℝ) (i j : ι) : F.centeredEdge b i j = F.centeredEdge b j i := by
  simp only [centeredEdge,F.H_symm i j,add_comm (F.y i),eq_comm (a := i) (b := j)]

lemma signValue_insert {i : ι} {I : Finset ι} (hi : i ∉ I) (b : ℝ) (v : ι → ℝ) :
    F.signValue b (insert i I) v = F.signValue b I v + v i * ∑ j ∈ I, F.centeredEdge b i j * v j := by
  have hs : (∑ j ∈ I, v j * F.centeredEdge b j i * v i) =
      v i * ∑ j ∈ I, F.centeredEdge b i j * v j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [F.centeredEdge_symm b j i]; ring
  have ht : (∑ j ∈ I, v i * F.centeredEdge b i j * v j) =
      v i * ∑ j ∈ I, F.centeredEdge b i j * v j := by simp only [mul_sum,mul_assoc]
  simp only [signValue,sum_insert hi,sum_add_distrib,hs,ht,
    show F.centeredEdge b i i = 0 by simp [centeredEdge]]
  ring

/-- The centered sign form can always be made nonnegative by successively
choosing one of the two signs. This avoids introducing a random variable
just for the half-subset average. -/
lemma some_sign (b : ℝ) (I : Finset ι) :
    ∃ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) ∧ 0 ≤ F.signValue b I v := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp,by simp [signValue]⟩
  | @insert i I hi ih =>
    obtain ⟨v,hv,h⟩ := ih
    let z := ∑ j ∈ I, F.centeredEdge b i j * v j
    let w (j : ι) := if j = i then (if 0 ≤ z then 1 else -1) else v j
    have hw (j : ι) (hj : j ∈ I) : w j = v j := ite_eq_right (fun e : j = i => hi (e ▸ hj))
    refine ⟨w,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp only [w,ite_true]; split <;> simp
      · rw [hw j hj]; exact hv j hj
    · have he : F.signValue b I w = F.signValue b I v := by
        unfold signValue
        exact congrArg (· / 2) (sum_congr rfl fun j hj => sum_congr rfl fun k hk => by
          rw [hw j hj,hw k hk])
      have hz : (∑ j ∈ I, F.centeredEdge b i j * w j) = z :=
        sum_congr rfl fun j hj => by rw [hw j hj]
      rw [F.signValue_insert hi,he,hz,show w i = if 0 ≤ z then 1 else -1 by simp [w]]
      split <;> linarith

lemma centered_score (b C : ℝ) (I : Finset ι) :
    F.score (C-b*((I.card:ℝ)-1)) I = F.signValue b I (fun _ => 1) + C*F.Y I := by
  have he (i j : ι) : F.centeredEdge b i j =
      F.H i j - b*(F.y i+F.y j) + (if j=i then 2*b*F.y i else 0) := by
    by_cases h : i = j
    · subst j; simp only [centeredEdge,ite_true,H]; ring
    · simp [centeredEdge,h,Ne.symm h]
  have hsum (i : ι) (hi : i ∈ I) : (∑ j ∈ I, F.centeredEdge b i j) =
      (∑ j ∈ I, F.H i j) - b*(I.card*F.y i+F.Y I) + 2*b*F.y i := by
    simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      sum_ite_eq',hi,ite_true,Y]
  have ht := sum_congr (rfl : I = I) hsum
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,Y] at ht
  simp only [score,S,Y,signValue,one_mul,mul_one,ht]
  ring

lemma sign_partition (b : ℝ) (I : Finset ι) {v : ι → ℝ}
    (hv : ∀ i ∈ I, v i = 1 ∨ v i = -1) :
    let J := I.filter (fun i => v i = 1)
    let L := I.filter (fun i => v i ≠ 1)
    F.signValue b I v + F.signValue b I (fun _ => 1) =
      2*(F.signValue b J (fun _ => 1) + F.signValue b L (fun _ => 1)) := by
  simp only [signValue,sum_filter,one_mul,mul_one]
  have he (i j : ι) (hi : i ∈ I) (hj : j ∈ I) :
      v i*F.centeredEdge b i j*v j + F.centeredEdge b i j =
        2*((if v i = 1 then (if v j = 1 then F.centeredEdge b i j else 0) else 0) +
          (if v i ≠ 1 then (if v j ≠ 1 then F.centeredEdge b i j else 0) else 0)) := by
    rcases hv i hi with h₁ | h₁ <;> rcases hv j hj with h₂ | h₂ <;>
      rw [h₁,h₂] <;> norm_num <;> ring
  have ht := sum_congr (rfl : I = I) (fun i hi => sum_congr (rfl : I = I) (fun j hj => he i j hi hj))
  have hsum (p : Prop) [Decidable p] (f : ι → ℝ) :
      (∑ j ∈ I, if p then f j else 0) = if p then (∑ j ∈ I, f j) else 0 := by
    by_cases h : p <;> simp [h]
  simp only [sum_add_distrib,← mul_sum,hsum] at ht
  linarith only [ht]

end PachSelection.FacetWeights
