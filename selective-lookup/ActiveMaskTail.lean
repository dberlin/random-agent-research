module

public import ActiveMaskCircuit

/-! Negative exponential moment of the number of active positions. -/
set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.ActiveMask
open Finset Real
open scoped Classical
noncomputable section

def bad {B : ℕ} (A : Fin B → Bool) : ℝ := if ((active A).card : ℝ) < (B : ℝ) / 4 then 1 else 0

theorem moment (B : ℕ) :
    (∑ A : Fin B → Bool, exp (-((active A).card : ℝ))) = (1 + exp (-1)) ^ B := by
  let w (_ : Fin B) (t : Bool) : ℝ := if t then exp (-1) else 1
  have h (A : Fin B → Bool) : exp (-((active A).card : ℝ)) = ∏ i, w i (A i) := by
    simp only [w, ← prod_filter, prod_const, ← Real.exp_nat_mul, mul_neg_one,active]
  rw [sum_congr rfl (fun A _ => h A), ← Fintype.prod_sum w]
  simp [w,add_comm]

theorem tail_exact (B : ℕ) :
    (Finset.expect univ fun A : Fin B → Bool => bad A) ≤
      exp ((B : ℝ) / 4) * ((1 + exp (-1)) / 2) ^ B := by
  rw [expect_eq_sum_div_card,card_univ]
  have hcard : (Fintype.card (Fin B → Bool) : ℝ) = 2 ^ B := by simp
  rw [hcard,div_pow,← mul_div_assoc,← moment, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun A _ => ?_
  rw [← exp_add]
  unfold bad
  split
  · exact Real.one_le_exp (by linarith)
  · exact (Real.exp_pos _).le

theorem tail (B : ℕ) :
    (Finset.expect univ fun A : Fin B → Bool => bad A) ≤ exp (-(B : ℝ) / 20) := by
  apply (tail_exact B).trans
  have h : exp (-1) ≤ 2 / 5 := by
    rw [exp_neg,inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hl : (1 + exp (-1)) / 2 ≤ exp (-3 / 10) := by linarith [Real.add_one_le_exp (-3 / 10)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl B)
    (Real.exp_pos ((B : ℝ) / 4)).le).trans_eq
  rw [← exp_nat_mul, ← exp_add]; congr 1; ring

end
end SelectiveLookup.ActiveMask
