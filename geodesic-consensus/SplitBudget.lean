module

public import ZigTransfer
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset
noncomputable section

def splitCost (q k : ℕ) := (Real.sqrt (min k (q-k) : ℕ))⁻¹

def splitSum (r n : ℕ) := ∑ i ∈ range n, splitCost (r+1) (i+1)

lemma splitSum_succ (r n : ℕ) : splitSum r (n+1) = splitSum r n + splitCost (r+1) (n+1) :=
  sum_range_succ _ _

lemma splitSum_pos {r : ℕ} (pos : 0 < r) : 0 < splitSum r r := by
  apply sum_pos
  · intro i hi
    have h : 0 < min (i+1) (r+1-(i+1)) := lt_min (by omega) (by rw [mem_range] at hi; omega)
    exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h))
  · exact ⟨0,mem_range.mpr pos⟩

private lemma half (n : ℕ) :
    (∑ i ∈ range n, (Real.sqrt (↑(i+1) : ℝ))⁻¹) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have step : (Real.sqrt ((n:ℝ)+1))⁻¹ ≤ 2 * (Real.sqrt (n+1) - Real.sqrt n) := by
      rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
      nlinarith only [Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
        Real.sq_sqrt (Nat.cast_nonneg n),sq_nonneg (Real.sqrt ((n:ℝ)+1) - Real.sqrt n)]
    linarith only [step,ih]

/-- Count the middle summand only once, also when the two halves differ in size. -/
theorem split_sum (r : ℕ) : splitSum r r ^ 2 ≤ 8 * (r+1 : ℝ) := by
  let a := r/2
  let b := r-a
  have ab : a+b = r := by omega
  have front : splitSum r a ≤ 2 * Real.sqrt a := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (half a)
    intro i hi
    rw [mem_range] at hi
    rw [splitCost,min_eq_left (by omega)]
  have back : (∑ i ∈ range b, splitCost (r+1) (a+i+1)) ≤ 2 * Real.sqrt b := by
    rw [← sum_range_reflect (fun i => splitCost (r+1) (a+i+1)) b]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (half b)
    intro i hi
    rw [mem_range] at hi
    rw [splitCost,min_eq_right (by omega),show r+1-(a+(b-1-i)+1) = i+1 by omega]
  have h : splitSum r r ≤ 2 * Real.sqrt a + 2 * Real.sqrt b := by
    suffices splitSum r (a+b) ≤ 2 * Real.sqrt a + 2 * Real.sqrt b by rwa [ab] at this
    unfold splitSum
    rw [sum_range_add]
    exact add_le_add front back
  have nonneg : 0 ≤ splitSum r r := sum_nonneg fun _ _ => by unfold splitCost; positivity
  have cast : (a:ℝ)+b = r := by exact_mod_cast ab
  nlinarith only [sq_le_sq₀ nonneg (by positivity) |>.mpr h,cast,
    Real.sq_sqrt (Nat.cast_nonneg a),Real.sq_sqrt (Nat.cast_nonneg b),
    sq_nonneg (Real.sqrt a - Real.sqrt b)]

end
end GeodesicConsensus.Reference
