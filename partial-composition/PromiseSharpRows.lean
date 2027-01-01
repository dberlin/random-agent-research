module

public import PromiseSharpExample
public import PromiseCodeTensor

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset MajoritySeed Unbounded.PromiseCode
open scoped Classical
variable {G : ℕ} {m : Fin G → ℕ}

/-- Sum all first-difference classes simultaneously. A changed message
part pays the reciprocal of its alphabet size. -/
def toll {n : ℕ} (x y : Message n) : ℝ := if y = x then 1 else ((2:ℝ)^n)⁻¹

lemma toll_sum {n : ℕ} (x : Message n) : ∑ y, toll x y ≤ 2 := by
  calc
    _ ≤ ∑ y, ((if y = x then (1:ℝ) else 0) + ((2:ℝ)^n)⁻¹) := by
      refine sum_le_sum fun y _ => ?_
      unfold toll
      split <;> simp [show 0 ≤ ((2:ℝ)^n)⁻¹ by positivity]
    _ = 2 := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      simp [Message,Cube,show (2:ℝ)^n ≠ 0 by positivity]
      norm_num

lemma toll_total (x : Payload m) :
    ∑ y : Payload m, ∏ i, toll (x i) (y i) ≤ (2:ℝ)^G := by
  rw [← Fintype.prod_sum (κ:=fun i => Message (m i)) (fun i z => toll (x i) z)]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s:=univ) (f:=fun i => ∑ y, toll (x i) y) (g:=fun _ => (2:ℝ))
      (fun i _ => sum_nonneg fun y _ => by unfold toll; split <;> positivity)
      (fun i _ => toll_sum (x i))

lemma toll_bound (x y : Payload m) (s : Fin G) (agree : ∀ i < s, x i = y i) :
    ((2:ℝ)^(∑ i ∈ univ.filter (s ≤ ·), m i))⁻¹ ≤ ∏ i, toll (x i) (y i) := by
  rw [sum_filter,← prod_pow_eq_pow_sum,← prod_inv_distrib]
  refine prod_le_prod₀ (fun i _ => by positivity) ?_
  intro i _
  by_cases h : s ≤ i
  · rw [ite_eq_left h,toll]
    split
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact le_rfl
  simp [h,toll,agree i (lt_of_not_ge h)]

/-- A row bound uniform over every set of completions. `same` pays for
zero off-diagonal cost only at x; the sum over other rows uses the entire
message space exactly once. -/
lemma row_sum {X : Type} [Fintype X] (c : X → Payload m) (inj : Function.Injective c)
    (x : X) (f : X → ℝ) (diag : f x = 1)
    (off : ∀ y, y ≠ x → f y ≤ ((2:ℝ)^G)⁻¹ * ∏ i, toll (c x i) (c y i)) :
    ∑ y, f y ≤ 2 := by
  let h := fun z : Payload m => ∏ i, toll (c x i) (z i)
  have sub : ∑ y ∈ univ.erase x, h (c y) ≤ 2^G := by
    have eq : (∑ z ∈ (univ.erase x).image c, h z) = ∑ y ∈ univ.erase x, h (c y) :=
      sum_image inj.injOn
    rw [← eq]
    have nn (z : Payload m) : 0 ≤ h z := by
      apply prod_nonneg
      intro i _
      unfold toll; split <;> positivity
    exact (sum_le_univ_sum_of_nonneg nn).trans (toll_total (c x))
  rw [← sum_erase_add _ _ (mem_univ x),diag]
  have rest : ∑ y ∈ univ.erase x, f y ≤ 1 := by
    apply le_trans (sum_le_sum fun y hy => off y (mem_erase.mp hy).1)
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ ((2:ℝ)^G)⁻¹)).trans_eq
      (inv_mul_cancel₀ (by positivity))
  linarith

end PartialComposition.Sharp
