module
public import UnboundedComposition
@[expose] public section
namespace PartialComposition.Unbounded
open Finset
open scoped Classical

/-- The real-valued repair budget can be rounded down. -/
theorem product_charge {I : Type} [Fintype I] (ρ : I → ℝ) (pos : ∀ i, 0 ≤ ρ i) :
    ∃ r : ℕ, (r:ℝ) ≤ 34 * (∑ i, ρ i) ∧ (∏ i, (1 + 17 * ρ i)) ≤ (2 : ℝ)^(r+1) := by
  have half : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  let r := ⌊34 * (∑ i, ρ i)⌋₊
  refine ⟨r,Nat.floor_le (mul_nonneg (by norm_num) (sum_nonneg fun i _ => pos i)),?_⟩
  have round : 34 * (∑ i, ρ i) < (r:ℝ) + 1 := Nat.lt_floor_add_one _
  calc
    _ ≤ ∏ i, Real.exp (17 * ρ i) := by
      apply prod_le_prod₀
      · intro i _; exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (pos i))
      · intro i _; rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (17 * ∑ i, ρ i) := by rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp (((r+1 : ℕ) : ℝ) * (1/2)) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le half _

/-- Pay a full outer degree instead of repairing an expensive row. -/
theorem trim_charge {I : Type} [Fintype I] (η : I → ℝ) (pos : ∀ i, 0 ≤ η i) :
    ∃ (E : Finset I) (ρ : I → ℝ) (r : ℕ), (∀ i, 0 ≤ ρ i) ∧
      (∀ i, i ∉ E → ρ i = η i ∧ 34*η i ≤ 1) ∧
      (∏ i, (1 + 17 * ρ i)) ≤ (2:ℝ)^(r+1) ∧
      (E.card:ℝ) + r ≤ ∑ i, min 1 (34 * η i) := by
  let E := univ.filter fun i => 1 ≤ 34 * η i
  let ρ := fun i => if i ∈ E then 0 else η i
  have nn (i) : 0 ≤ ρ i := by unfold ρ; split <;> [exact le_rfl; exact pos i]
  have low (i) (h : i ∉ E) : ρ i = η i ∧ 34 * η i ≤ 1 := by
    exact ⟨ite_eq_right h,le_of_not_ge fun he => h (mem_filter.mpr ⟨mem_univ i,he⟩)⟩
  obtain ⟨r,bound,charge⟩ := product_charge ρ nn
  refine ⟨E,ρ,r,nn,low,charge,(add_le_add_right bound (E.card:ℝ)).trans ?_⟩
  have count : (E.card:ℝ) = ∑ i, if i ∈ E then (1:ℝ) else 0 := by simp
  rw [count,mul_sum,← sum_add_distrib]
  apply sum_le_sum; intro i _
  by_cases h : i ∈ E
  · rw [ite_eq_left h,min_eq_left (mem_filter.mp h).2]; simp [ρ,h]
  · rw [ite_eq_right h,zero_add,(low i h).1,min_eq_right (low i h).2]

#check product_charge
#print axioms product_charge
#check trim_charge
#print axioms trim_charge
end PartialComposition.Unbounded
