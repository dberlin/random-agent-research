module

public import ExteriorConeSeedCheck
public import ExteriorConeSeriesError

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Finset

namespace Weight

def rowMass : List ℤ → ℕ
  | [] => 0
  | i :: t => i.natAbs + rowMass t

def copies (k : ℕ) := if k = 0 then 1 else 2

/-- Accumulate integer numerators before applying the common denominator. -/
def weighted (w : ℕ → ℕ) (k : ℕ) : Rows → ℕ
  | [] => 0
  | row :: t => copies k * rowMass row * w k + weighted w (k+1) t

end Weight
open Weight

def valueCost (r : Rows) : ℚ := weighted (fun _ => 1) 0 r / (2^100 : ℚ)

def firstCost (r : Rows) : ℚ := weighted (fun k => 4*k^2) 0 r / (2^100 * 11 : ℚ)

def secondCost (r : Rows) : ℚ := weighted (fun k => 8*k^2*(k^2-1)) 0 r / (2^100 * 363 : ℚ)

noncomputable section
local notation "I" => Set.Icc (-2.25:ℝ) 3.25
variable {τ a x : ℝ}

private lemma rowMass_eq (row : List ℤ) :
    (rowMass row:ℝ) = ∑ i ∈ range row.length, |((row[i]?.getD 0:ℤ):ℝ)| := by
  induction row with
  | nil => simp [rowMass]
  | cons i t ih =>
    rw [List.length_cons, sum_range_succ', rowMass, Nat.cast_add, ih, add_comm]
    simp

private lemma coeff_le (hτ : |82*τ-1| ≤ 1) (row : List ℤ) :
    |coeff τ row| ≤ (rowMass row:ℝ) / 2^100 := by
  rw [coeff, rowMass_eq, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^100)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (cheb_bound hτ _))
    (by positivity)

private lemma weighted_eq (w : ℕ → ℕ) (r : Rows) (k : ℕ) :
    (weighted w k r:ℝ) = ∑ i ∈ range r.length,
      (copies (k+i):ℝ) * rowMass (r[i]?.getD []) * w (k+i) := by
  induction r generalizing k with
  | nil => simp [weighted]
  | cons row t ih =>
    rw [List.length_cons, sum_range_succ', weighted, Nat.cast_add, ih, add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero,
      Nat.cast_mul, Nat.add_assoc, Nat.add_comm 1]

private def ordinary (r : Rows) (τ : ℝ) (k : ℕ) :=
  (copies k:ℝ) * coeff τ (r[k]?.getD [])

private lemma value_eq (r : Rows) (τ : ℝ) :
    value r τ = Backward.series (r.length-1) (ordinary r τ) := by
  funext z
  simp [value, f, Backward.series, ordinary, copies, mul_assoc, mul_sum]

private lemma cost_le (r : Rows) (hτ : |82*τ-1| ≤ 1) (w : ℕ → ℕ) (d : ℝ) (hd : 0 ≤ d) :
    ∑ k ∈ range (r.length-1+1), |ordinary r τ k| * ((w k:ℝ) / d) ≤
      (weighted w 0 r:ℝ) / (2^100*d) := by
  rw [weighted_eq]
  simp only [Nat.zero_add]
  cases r with
  | nil => simp [ordinary, coeff]
  | cons row t =>
    rw [List.length_cons, Nat.add_sub_cancel, sum_div]
    refine sum_le_sum fun k _ => ?_
    rw [ordinary, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ copies k)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coeff_le hτ _) (by positivity))
      (by positivity : (0:ℝ) ≤ (w k:ℝ) / d)).trans_eq ?_
    rw [← mul_div_assoc (copies k:ℝ), div_mul_div_comm]

theorem value_le (r : Rows) (hτ : |82*τ-1| ≤ 1) (hx : x ∈ I) :
    |value r τ x| ≤ (valueCost r:ℝ) := by
  rw [value_eq, valueCost]
  push_cast
  refine (Backward.series_value_bound _ _ hx).trans ?_
  simpa using cost_le r hτ (fun _ => 1) 1 zero_le_one

theorem first_le (r : Rows) (hτ : |82*τ-1| ≤ 1) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |diffAt a (value r τ) x| ≤ (firstCost r:ℝ) := by
  rw [value_eq, firstCost]
  push_cast
  refine (Backward.series_first_bound _ _ ha hx hne).trans (le_trans ?_
    (cost_le r hτ (fun k => 4*k^2) 11 (by norm_num)))
  refine le_of_eq (sum_congr rfl fun k _ => ?_)
  push_cast
  ring

theorem second_le (r : Rows) (hτ : |82*τ-1| ≤ 1) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |diffAt a (diffAt a (value r τ)) x| ≤ (secondCost r:ℝ) := by
  rw [value_eq, secondCost]
  push_cast
  refine (Backward.series_second_bound _ _ ha hx hne).trans (le_trans ?_
    (cost_le r hτ (fun k => 8*k^2*(k^2-1)) 363 (by norm_num)))
  refine le_of_eq (sum_congr rfl fun k _ => ?_)
  by_cases hk : k = 0
  · simp [hk]
  have hk' : 1 ≤ k^2 := Nat.one_le_pow _ _ (Nat.one_le_iff_ne_zero.mpr hk)
  rw [Nat.cast_mul, Nat.cast_sub hk']
  push_cast
  ring

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
