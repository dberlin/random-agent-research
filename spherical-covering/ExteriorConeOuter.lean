module

public import ExteriorCheb

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Outer
open Finset

def eval (n : ℕ) (X : ℝ) (c : ℕ → ℂ) :=
  c 0 + 2 * ∑ i ∈ range n, c (i+1) * (cheb X (i+1) : ℂ)

def near (c : ℕ → ℂ) (i : ℕ) := c (i+1) + c (if i = 0 then 1 else i-1)

theorem eval_near {n : ℕ} (X : ℝ) (c : ℕ → ℂ) (hc : ∀ i, n < i → c i = 0) :
    eval (n+1) X (near c) = 2*(X:ℂ)*eval n X c := by
  have shift : (∑ i ∈ range (n+1), c (i+2) * (cheb X (i+1) : ℂ)) + c 1 =
      ∑ i ∈ range n, c (i+1) * (cheb X i : ℂ) := by
    rw [sum_range_succ, hc (n+2) (by omega), zero_mul, add_zero]
    have h := sum_range_succ' (fun i => c (i+1) * (cheb X i : ℂ)) n
    rw [sum_range_succ, hc (n+1) (by omega), zero_mul, add_zero, cheb, Complex.ofReal_one,
      mul_one] at h
    exact h.symm
  have step : (∑ i ∈ range n, c (i+1) * (cheb X i : ℂ)) +
      (∑ i ∈ range n, c (i+1) * (cheb X (i+2) : ℂ)) =
      2*(X:ℂ) * ∑ i ∈ range n, c (i+1) * (cheb X (i+1) : ℂ) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [cheb]
    push_cast
    ring
  unfold eval near
  simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, add_mul, sum_add_distrib]
  rw [eq_sub_of_add_eq shift, sum_range_succ' (fun i => c i * (cheb X (i+1) : ℂ)),
    cheb, eq_sub_of_add_eq step]
  ring

theorem norm_eval (n : ℕ) {X : ℝ} (c : ℕ → ℂ) (hX : |X| ≤ 1) :
    ‖eval n X c‖ ≤ ‖c 0‖ + 2 * ∑ i ∈ range n, ‖c (i+1)‖ := by
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_mul, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)) (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (cheb_bound hX _)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Outer
