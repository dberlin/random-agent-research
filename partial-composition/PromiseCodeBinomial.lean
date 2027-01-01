module

public import PromiseCodeError
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

def half (m : ℕ) (x : ℝ) := ∑ j ∈ (Finset.range (2*m+1)).filter (fun j => m ≤ j),
  x^j * (1-x)^(2*m-j) * (2*m).choose j

lemma near_one {m : ℕ} (pos : 0 < m) {x : ℝ} (lo : 31/32 ≤ x) (hi : x ≤ 1) :
    |half m x - 1| ≤ 1/8 := by
  let S := Finset.range (2*m+1)
  let T := S.filter fun j => ¬ m ≤ j
  let a := fun j => x^j * (1-x)^(2*m-j) * (2*m).choose j
  have xp : 0 ≤ x := by linarith
  have yp := sub_nonneg.mpr hi
  have total : half m x + ∑ j ∈ T, a j = 1 := by
    change (∑ j ∈ S.filter (fun j => m ≤ j),a j) + _ = _
    unfold T
    rw [sum_filter_add_sum_filter_not]
    unfold S a
    rw [← add_pow,add_comm x,sub_add_cancel,one_pow]
  have nn : 0 ≤ ∑ j ∈ T, a j := sum_nonneg fun _ _ => by unfold a; positivity
  have bound (j : ℕ) (hj : j ∈ T) : a j ≤ (1/32:ℝ)^m * (2*m).choose j := by
    have lt := (mem_filter.mp hj).2
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ (1-x)^(2*m-j) := mul_le_of_le_one_left (by positivity) (pow_le_one₀ xp hi)
      _ ≤ (1-x)^m := pow_le_pow_of_le_one yp (by linarith) (by omega)
      _ ≤ _ := pow_le_pow_left₀ yp (by linarith) _
  have count : ∑ j ∈ S, ((2*m).choose j : ℝ) = 2^(2*m) := by
    simpa [S,show (1:ℝ)+1=2 by norm_num] using (add_pow (1:ℝ) 1 (2*m)).symm
  rw [abs_of_nonpos (by linarith only [total,nn] : half m x - 1 ≤ 0)]
  calc
    _ = ∑ j ∈ T, a j := by linarith only [total]
    _ ≤ ∑ j ∈ T, (1/32:ℝ)^m * (2*m).choose j := sum_le_sum bound
    _ ≤ ∑ j ∈ S, (1/32:ℝ)^m * (2*m).choose j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = ((1/32:ℝ)*2^2)^m := by rw [← mul_sum,count,pow_mul,mul_pow]
    _ ≤ ((1/32:ℝ)*2^2)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) pos
    _ ≤ _ := by norm_num


end PartialComposition.Unbounded.PromiseCode
