module

public import FEIMoment

/-! Size bias. The empty set gets weight zero and a positive dummy divisor.
The exponential estimate is the tangent inequality averaged over a set. -/

@[expose] public section
namespace FEI
noncomputable section
open Finset Real
variable {n : ℕ}

theorem incidence (g : Finset (Fin n) → Fin n → ℝ) :
    ∑ S, ∑ i ∈ S, g S i = ∑ i, ∑ S : Finset (Fin n) with i ∈ S, g S i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  simp

theorem influence_size (p : Spectrum n) :
    influence p = ∑ S, (S.card : ℝ) * p S := by
  have h := incidence (fun S _ => p S)
  simpa only [influence,marginal,sum_const,nsmul_eq_mul,sum_filter] using h.symm

def divisor (S : Finset (Fin n)) : ℝ := if S = ∅ then 1 else S.card

theorem divisor_pos (S : Finset (Fin n)) : 0 < divisor S := by
  unfold divisor
  split
  · exact one_pos
  next h => exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)

private theorem mean_exp (S : Finset (Fin n)) (g : Fin n → ℝ) (u : ℝ)
    (hu : ∑ i ∈ S, g i = S.card * u) : (S.card : ℝ) * exp u ≤ ∑ i ∈ S, exp (g i) := by
  calc
    _ = ∑ i ∈ S, (g i - u + 1) * exp u := by
      rw [← sum_mul,sum_add_distrib,sum_sub_distrib,hu,sum_const,sum_const,nsmul_eq_mul,
        nsmul_eq_mul]; ring
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (g i - u)) (exp_pos u).le
      rwa [← exp_add,sub_add_cancel] at h

theorem size_tilt (bb : BonamiBeckner) (f : Cube n → Bool) {h : ℝ} (hh : 0 < h) (ht : h < 1) :
    let p := spectrum f
    let c := -log ((1-h)/(1+h))/h
    ∑ S : Finset (Fin n), (S.card : ℝ) * p S *
      exp (h * (weight p S / divisor S - c * (divisor S - 1))) ≤ influence p := by
  intro p c
  let a := log ((1-h)/(1+h))
  let g := fun (S : Finset (Fin n)) (i : Fin n) =>
    h * info (marginal p i) + a * (S.card - 1 : ℝ)
  calc
    _ ≤ ∑ S : Finset (Fin n), ∑ i ∈ S, p S * exp (g S i) := by
      refine sum_le_sum fun S _ => ?_
      rw [← mul_sum,mul_comm (S.card : ℝ),mul_assoc]
      refine mul_le_mul_of_nonneg_left (mean_exp S (g S) _ ?_) ((law f).1 S)
      by_cases hs : S = ∅
      · simp [hs]
      have hk : (S.card : ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hs)).ne'
      simp only [g,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,weight,divisor,
        ite_eq_right hs]
      change h * _ + _ = _ * (h * (_ - (-a/h) * _))
      field_simp; ring
    _ = ∑ i, ∑ S : Finset (Fin n) with i ∈ S, p S * exp (g S i) :=
      incidence (fun S i => p S * exp (g S i))
    _ ≤ _ := sum_le_sum fun i _ => tilted_bound bb f i hh ht

theorem size_budget (p : Spectrum n) {M : ℝ} (hm : 0 ≤ M) :
    budget p M = ∑ S : Finset (Fin n), (S.card : ℝ) * p S *
      min (M / divisor S) (weight p S / divisor S) := by
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : S = ∅
  · simp [hs,weight,min_eq_right hm]
  have hd := divisor_pos S
  rw [mul_comm (S.card : ℝ),mul_assoc,min_div_div_right hd.le,
    show (S.card : ℝ) = divisor S by simp [divisor,hs],mul_div_cancel₀ _ hd.ne']

end
end FEI

#print axioms FEI.size_tilt
#print axioms FEI.size_budget
