module

public import FaceSignedBlocks

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Layer
open Real

def budget (m : ℕ) : ℝ := if m = 0 then 0 else 1+log (m:ℝ)

lemma budget_nonneg (m : ℕ) : 0 ≤ budget m := by
  unfold budget
  split
  · exact le_rfl
  next hm =>
    have h : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    exact add_nonneg zero_le_one (Real.log_nonneg h)

lemma budget_step (m : ℕ) : budget m + 1/((m:ℝ)+1) ≤ budget (m+1) := by
  by_cases hm : m = 0
  · simp [hm,budget]
  have h : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hh := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1) by positivity)
  rw [Real.log_div h.ne' (by positivity)] at hh
  have he : (m:ℝ)/(m+1)+1/(m+1) = 1 := by rw [← add_div,div_self (by positivity)]
  simp only [budget,ite_eq_right hm,ite_eq_right (Nat.succ_ne_zero m),Nat.cast_add,Nat.cast_one]
  linarith only [he,hh]

lemma gap_sq (m : ℕ) : (√((m:ℝ)+1)-√(m:ℝ))^2 ≤ 1/((m:ℝ)+1) := by
  have hp := Real.sqrt_nonneg (m:ℝ)
  have hq := Real.sqrt_nonneg ((m:ℝ)+1)
  have hd : (√((m:ℝ)+1)-√(m:ℝ))*(√((m:ℝ)+1)+√(m:ℝ)) = 1 := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; ring
  have hh : (m:ℝ)+1 ≤ (√((m:ℝ)+1)+√(m:ℝ))^2 := by
    rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by rw [← mul_pow,hd,one_pow])

lemma budget_merge {e x : ℝ} (m : ℕ) (he : 0 ≤ e) :
    √e * √(budget m)+x*(√((m:ℝ)+1)-√(m:ℝ)) ≤ √(e+x^2)*√(budget (m+1)) := by
  let y := √((m:ℝ)+1)-√(m:ℝ)
  have hb := budget_nonneg m
  have hh : budget m+y^2 ≤ budget (m+1) :=
    (add_le_add le_rfl (gap_sq m)).trans (budget_step m)
  have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ e+x^2 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (budget_nonneg _)]
  refine le_trans ?_ ht
  have hid : (√e*√(budget m)+x*y)^2+(√e*y-x*√(budget m))^2 = (e+x^2)*(budget m+y^2) := by
    calc
      _ = ((√e)^2+x^2)*((√(budget m))^2+y^2) := by ring
      _ = _ := by rw [Real.sq_sqrt he,Real.sq_sqrt hb]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hid.le

end PachSelection.GramLift.Layer
