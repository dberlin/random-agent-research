module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.ScalarLimit
open Finset

/-- The attenuation price before summing the flattening factors. -/
def bill (J : ℕ) (x : ℝ) :=
  ∑ j ∈ range (J+1), (2:ℝ)^(J-j) * min 4 ((2^j*x)^2)

private def credit (x : ℝ) := if x ≤ 2 then 6*x-x^2 else 8

private lemma recur (x : ℝ) :
    2*min 4 (x^2)+credit (2*x) ≤ 2*credit x := by
  have lo := min_le_right (4:ℝ) (x^2)
  have hi := min_le_left (4:ℝ) (x^2)
  unfold credit
  split
  · rename_i small
    rw [ite_eq_left (show x ≤ 2 by linarith)]
    linarith only [lo]
  · rename_i large
    split
    · rename_i mid
      have h := mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ 2-x by linarith)
      linarith only [lo,h]
    · linarith only [hi]

private lemma bill_bound (J : ℕ) {x : ℝ} (hx : 0 ≤ x) : bill J x ≤ 2^J*credit x := by
  induction J generalizing x with
  | zero =>
    simp only [bill,zero_add,sum_range_one,tsub_zero,pow_zero,one_mul]
    have h := recur x
    have pos : 0 ≤ credit (2*x) := by
      unfold credit
      split
      · rename_i le
        nlinarith only [mul_nonneg hx (show 0 ≤ 6-2*x by linarith)]
      · norm_num
    linarith only [h,pos]
  | succ J ih =>
    have step : bill (J+1) x = bill J (2*x) + 2^(J+1)*min 4 (x^2) := by
      rw [bill,sum_range_succ',bill]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,tsub_zero,pow_zero,one_mul]
    rw [step,pow_succ]
    have l := ih (show 0 ≤ 2*x by positivity)
    have k := mul_le_mul_of_nonneg_left (recur x) (show 0 ≤ (2:ℝ)^J by positivity)
    linarith only [l,k]

theorem charge (J : ℕ) {x : ℝ} (hx : 0 ≤ x) : bill J x ≤ 6*2^J*x := by
  have h : credit x ≤ 6*x := by
    unfold credit
    split
    · linarith only [sq_nonneg x]
    · linarith
  exact (bill_bound J hx).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

end PartialComposition.ScalarLimit
