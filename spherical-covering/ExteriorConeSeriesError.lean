module

public import ExteriorConeBackwardError
import all ExteriorConeBackwardError

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward
open Finset Hermite Set

local notation "I" => Icc (-2.25:ℝ) 3.25
variable {a x : ℝ}

private lemma weighted (n : ℕ) (c v M : ℕ → ℝ) (hv : ∀ k, |v k| ≤ M k) :
    |∑ k ∈ range (n+1), c k * v k| ≤ ∑ k ∈ range (n+1), |c k| * M k := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)

private lemma value_sum (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    series n c x = ∑ k ∈ range (n+1), c k * mode k x := by
  rw [sum_range_succ', series, mode_eq 0, cheb, mul_one, add_comm]

theorem series_value_bound (n : ℕ) (c : ℕ → ℝ) (hx : x ∈ I) :
    |series n c x| ≤ ∑ k ∈ range (n+1), |c k| := by
  rw [value_sum]
  simpa only [mul_one] using weighted n c (fun k => mode k x) (fun _ => 1)
    (fun k => cheb01_bound k (inside hx))

theorem series_first_bound (n : ℕ) (c : ℕ → ℝ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |diffAt a (series n c) x| ≤ ∑ k ∈ range (n+1), |c k| * ((k:ℝ)^2 / 2.75) := by
  rw [first_series, sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, add_zero]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (first_mode ha hx hne _) (abs_nonneg _)

theorem series_second_bound (n : ℕ) (c : ℕ → ℝ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |diffAt a (diffAt a (series n c)) x| ≤
      ∑ k ∈ range (n+1), |c k| * ((k:ℝ)^2 * ((k:ℝ)^2-1) / (6*2.75^2)) := by
  rw [second_series n c hne, sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, mul_zero, add_zero]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (second_mode ha hx hne _) (abs_nonneg _)

theorem series_value_error (n : ℕ) (c d : ℕ → ℝ) (hx : x ∈ I) :
    |series n c x - series n d x| ≤ ∑ k ∈ range (n+1), |c k - d k| := by
  simpa only [value_sum, sub_mul, sum_sub_distrib] using
    series_value_bound n (fun k => c k - d k) hx

theorem series_first_error (n : ℕ) (c d : ℕ → ℝ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |diffAt a (series n c) x - diffAt a (series n d) x| ≤
      ∑ k ∈ range (n+1), |c k - d k| * ((k:ℝ)^2 / 2.75) := by
  simpa only [first_series, sub_mul, sum_sub_distrib] using
    series_first_bound n (fun k => c k - d k) ha hx hne

theorem series_second_error (n : ℕ) (c d : ℕ → ℝ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |diffAt a (diffAt a (series n c)) x - diffAt a (diffAt a (series n d)) x| ≤
      ∑ k ∈ range (n+1), |c k - d k| * ((k:ℝ)^2 * ((k:ℝ)^2-1) / (6*2.75^2)) := by
  simpa only [second_series n _ hne, sub_mul, sum_sub_distrib] using
    series_second_bound n (fun k => c k - d k) ha hx hne

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward
