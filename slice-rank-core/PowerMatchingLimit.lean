module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The balanced matching example of Theorem 33, with `n = t * b`. -/
@[expose] public section
namespace SliceCore.TensorTransport.Power.Passive
open Filter Finset
open scoped Topology

/-- For a positive block size none of the natural subtractions truncate. -/
theorem matchingRatio_eq_prod (t b : ℕ) (hb : 0 < b) :
    ((t * b).descFactorial t : ℝ) / (b : ℝ) ^ t =
      ∏ i ∈ range t, ((t : ℝ) - (i : ℝ) / b) := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc
    _ = ∏ i ∈ range t, ((t * b - i : ℕ) : ℝ) / (b : ℝ) := by
      rw [prod_div_distrib, prod_const, card_range]
    _ = _ := by
      refine prod_congr rfl fun i hi => ?_
      have hi' : i ≤ t * b := (mem_range.mp hi).le.trans (Nat.le_mul_of_pos_right t hb)
      rw [Nat.cast_sub hi', Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hb'.ne']

/-- The extreme factors bound the product. For `t = 1` both bounds are one. -/
theorem matchingRatio_bounds (t b : ℕ) (ht : 0 < t) (hb : 0 < b) :
    ((t : ℝ) - ((t : ℝ) - 1) / b) ^ t ≤ ((t * b).descFactorial t : ℝ) / (b : ℝ) ^ t ∧
      ((t * b).descFactorial t : ℝ) / (b : ℝ) ^ t ≤ (t : ℝ) ^ t := by
  rw [matchingRatio_eq_prod t b hb]
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_of_lt ht
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast Nat.one_le_of_lt hb
  have h₀ : 0 ≤ (t : ℝ) - ((t : ℝ) - 1) / b :=
    sub_nonneg.mpr ((div_le_self (sub_nonneg.mpr ht') hb').trans (sub_le_self _ zero_le_one))
  have lower (i : ℕ) (hi : i ∈ range t) :
      (t : ℝ) - ((t : ℝ) - 1) / b ≤ (t : ℝ) - (i : ℝ) / b := by
    have hi' : (i : ℝ) + 1 ≤ t := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hi')
      (Nat.cast_nonneg b)) _
  constructor
  · simpa only [prod_const, card_range] using prod_le_prod₀ (fun _ _ => h₀) lower
  · have upper (i : ℕ) (_ : i ∈ range t) : (t : ℝ) - (i : ℝ) / b ≤ t :=
      sub_le_self _ (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg b))
    simpa only [prod_const, card_range] using
      prod_le_prod₀ (fun i hi => h₀.trans (lower i hi)) upper

/-- The matching ratio approaches `t ^ t` along multiples of each fixed positive `t`. -/
theorem matchingRatio_tendsto (t : ℕ) (ht : 0 < t) :
    Tendsto (fun b : ℕ => ((t * b).descFactorial t : ℝ) / (b : ℝ) ^ t)
      atTop (𝓝 ((t : ℝ) ^ t)) := by
  have lo : Tendsto (fun b : ℕ => ((t : ℝ) - ((t : ℝ) - 1) / b) ^ t)
      atTop (𝓝 ((t : ℝ) ^ t)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (t : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((t : ℝ) - 1))).pow t
  have bounds := (eventually_gt_atTop (0 : ℕ)).mono fun b hb => matchingRatio_bounds t b ht hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

#check matchingRatio_eq_prod
#print axioms matchingRatio_eq_prod
#check matchingRatio_bounds
#print axioms matchingRatio_bounds
#check matchingRatio_tendsto
#print axioms matchingRatio_tendsto
end SliceCore.TensorTransport.Power.Passive
