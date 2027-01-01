module

public import PachRefineCuts

@[expose] public section
noncomputable section
namespace PachSelection.Refine

lemma cut_cost {d r V : ℝ} (hd : 4 ≤ d) (hr : 2 ≤ r*d) (hv : 0 < V) :
    2*(r^2/d+d^3)*(d^(-3:ℤ)+2*d) ≤ d^12/V*(2*(r^2/d)*d^(-3:ℤ)*V) := by
  have pos : 0 < d := by linarith
  have unit : 1 ≤ d := by linarith
  have high : 1 ≤ r^2*d^2 := by
    rw [← mul_pow]
    nlinarith only [hr]
  have lhs : r^2/d+d^3 ≤ 2*d^6*(r^2/d) := by
    have h := mul_le_mul_of_nonneg_right high (show 0 ≤ d^3 by positivity)
    have e : d^6*(r^2/d) = r^2*d^2*d^3 := by field_simp
    have y := mul_le_mul_of_nonneg_right (one_le_pow₀ unit (n:=6)) (show 0 ≤ r^2/d by positivity)
    linarith only [e,h,y]
  have rhs : d^(-3:ℤ)+2*d ≤ 3*d^4*d^(-3:ℤ) := by
    have e : d^4*d^(-3:ℤ) = d := by rw [zpow_neg,zpow_ofNat]; field_simp
    have y := mul_le_mul_of_nonneg_right (one_le_pow₀ unit (n:=4)) (show 0 ≤ d^(-3:ℤ) by positivity)
    linarith only [e,y]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left lhs (by norm_num)) rhs (by positivity) (by positivity)).trans ?_
  calc
    _ = (6*d^10)*(2*(r^2/d)*d^(-3:ℤ)) := by ring
    _ ≤ d^12*(2*(r^2/d)*d^(-3:ℤ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [show d^12 = d^2*d^10 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hd]) (by positivity)
    _ = _ := by field_simp

lemma cut_tail {d V m : ℝ} {n : ℕ} (hv : 0 < V) (hd : 0 ≤ d)
    (paid : 4*d^13 ≤ 2^n) (small : 2^n*m ≤ d*(2*V)) (hm : 0 ≤ m) :
    d^12/V*m ≤ 1/2 := by
  rcases hd.eq_or_lt with zero|pos
  · simp [← zero]
  have paid' := (mul_le_mul_of_nonneg_right paid hm).trans small
  rw [div_mul_eq_mul_div₀,div_le_iff₀ hv]
  apply le_of_mul_le_mul_left _ pos
  linarith only [paid']

end PachSelection.Refine
