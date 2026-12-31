module

public import ScalarOrder

@[expose] public section
noncomputable section
namespace PartialComposition.ScalarLimit
open Finset Polynomial Real
variable {z : ℂ}

private lemma compact (hz : ‖z‖ ≤ 1) (j : ℕ) : ‖z^((2:ℕ)^j)‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hz

lemma flattening (hz : ‖z‖ ≤ 1) (j : ℕ) : ‖1-z^((2:ℕ)^j)‖ ≤ 2^j * ‖1-z‖ := by
  induction j with
  | zero => simp
  | succ j h =>
    have hd : ‖1+z^((2:ℕ)^j)‖ ≤ 2 := (norm_add_le _ _).trans (by
      rw [norm_one]; linarith only [compact hz j])
    rw [pow_succ,pow_mul,show 1-(z^((2:ℕ)^j))^2 = (1+z^((2:ℕ)^j))*(1-z^((2:ℕ)^j)) by ring,
      norm_mul,pow_succ']
    rw [mul_assoc]
    exact mul_le_mul hd h (norm_nonneg _) (by norm_num)

lemma single (hz : ‖z‖ ≤ 1) (j : ℕ) :
    ‖z^((2:ℕ)^j)*(2-z^((2:ℕ)^j))‖ ≤ exp (min 4 ((2^j*‖1-z‖)^2)) := by
  let u := z^((2:ℕ)^j)
  have h : ‖1-u‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [compact hz j])
  have l : ‖1-u‖^2 ≤ min 4 ((2^j*‖1-z‖)^2) := le_min
    ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num))
    (pow_le_pow_left₀ (norm_nonneg _) (flattening hz j) 2)
  change ‖u*(2-u)‖ ≤ _
  rw [show u*(2-u) = 1-(1-u)^2 by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_pow,add_comm]
  exact (add_le_add l le_rfl).trans (add_one_le_exp _)

theorem growth (hz : ‖z‖ ≤ 1) (J : ℕ) :
    ‖(phi J).eval z‖ ≤ exp (6*2^J*‖1-z‖) := by
  refine le_trans ?_ (exp_le_exp.mpr (charge J (norm_nonneg (1-z))))
  rw [evaluation,norm_prod,bill,exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow,show (2:ℝ)^(J-j) = ↑((2:ℕ)^(J-j)) by simp,exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (single hz j) _

/-- The scalar growth condition is compatible with an arbitrarily
    long zero prefix in units of r. This concerns truncation only. -/
theorem obstruction (C : ℕ) :
    ∃ (r : ℕ) (P : ℂ[X]), 0 < r ∧ P.eval 1 = 1 ∧
      (∀ x : ℝ, x ∈ Set.Icc (0:ℝ) 1 → ∃ y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ P.eval (x:ℂ) = (y:ℂ)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ exp (6*r*‖1-z‖)) ∧
      (∀ d ≤ C*r, P.coeff d = 0) ∧ (∑ d ∈ range (C*r+1), P.coeff d) = 0 := by
  have h (d : ℕ) (hd : d ≤ C*2^C) : (phi C).coeff d = 0 :=
    (zero_order C).1 d (hd.trans_lt (by
      unfold threshold
      rw [add_mul,one_mul]
      exact Nat.lt_add_of_pos_right (by positivity)))
  refine ⟨2^C,phi C,by positivity,at_one C,fun _ hx => unit_interval C hx,?_,h,
    sum_eq_zero (fun d hd => h d (Nat.le_of_lt_succ (mem_range.mp hd)))⟩
  intro z hz
  push_cast
  exact growth hz C

end PartialComposition.ScalarLimit
