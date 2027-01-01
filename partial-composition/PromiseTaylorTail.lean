module

public import PromiseTaylorGrowth

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset Polynomial
open scoped Classical

variable {h : ℝ} {L j : ℕ} {α : Type}

/-- Extract a Taylor segment without assuming the indices have distinct
orders. In the application these indices are sets of corrected blocks. -/
theorem segment (s : Finset α) (a : α → ℝ) (n : α → ℕ) (j : ℕ) :
    Disk.partialSum (j+1) (∑ i ∈ s, C (a i:ℂ) * X^n i) =
      ((∑ i ∈ s.filter (fun i => n i ≤ j), a i : ℝ):ℂ) := by
  unfold Disk.partialSum
  simp only [finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_comm,Complex.ofReal_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq']
  simp only [mem_range,Nat.lt_succ_iff]

/-- A uniform estimate entirely on the interval of probability measures. -/
theorem tail (hp : 0 < h) (s : Finset α) (a : α → ℝ) (n : α → ℕ)
    (van : ∀ i ∈ s, L < n i → a i = 0)
    (bd : ∀ w : ℝ, 1 ≤ w → 2*h*(w-1) ≤ 1 → |∑ i ∈ s, a i * w^n i| ≤ 10/9)
    (pay : 20*L*Real.sqrt h < (j:ℝ)+1) :
    |(∑ i ∈ s.filter (fun i => n i ≤ j), a i) - ∑ i ∈ s, a i| ≤ 2/9 := by
  have g : ∀ w : ℂ, ‖w‖ ≤ 32 →
      ‖(∑ i ∈ s, C (a i:ℂ) * X^n i).eval w‖ ≤ 10/9 * Real.exp (20*Real.sqrt h)^L := by
    intro w hw
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact growth hp s a n van bd w hw
  have result := (Disk.tail (j+1) (by norm_num : (1:ℝ) ≤ 32) g).trans (spending h L j pay)
  rw [segment] at result
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] at result
  rw [← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm] at result
  exact result

end PartialComposition.Unbounded.PromiseTaylor
