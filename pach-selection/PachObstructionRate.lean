module

public import PachFiniteObstruction

@[expose] public section
noncomputable section
namespace PachSelection
open Real

lemma finite_obstruction_coarse {k : ℕ} (hk : 0 < k) :
    selectionConstant k ≤ 2*(27/8:ℝ)^(k+1)/(((k+1).factorial:ℝ)*ballKappa (k+1)) := by
  have hp := ballKappa_pos (Nat.succ_pos k)
  have hb := symmetryFactor_pos (k+1)
  refine (finite_obstruction hk).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (symmetryFactor _),
    ← mul_assoc _ (symmetryFactor _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (symmetryFactor_lower (k+1)) (by positivity))
  rw [mul_assoc,← mul_pow,show (27/8:ℝ)*(16/27) = 2 by norm_num,pow_succ' _ (k+1)]

/-- Quantitative `d^(-d/2) exp(O(d))` for the actual right-hand side of
Proposition 4 and Corollary 5, without postulating Stirling asymptotics. -/
theorem separated_bound_log : ∃ C : ℝ, ∀ d : ℕ, 0 < d →
    |log (2^d/(symmetryFactor d*d.factorial*ballKappa d)) + (d:ℝ)/2*log d| ≤ C*d := by
  obtain ⟨A,hA,he⟩ := factorial_ball_log_bound
  let B := log 2+(1-log (2*π))/2
  refine ⟨A+1+|B|+|log (16/27)|,?_⟩
  intro d hd
  have hp := symmetryFactor_pos d
  have hk := ballKappa_pos hd
  have h₁ := Real.log_le_log (show 0 < (16/27:ℝ)^d by positivity) (symmetryFactor_lower d)
  rw [log_pow] at h₁
  have h₂ := Real.log_nonpos hp.le (symmetryFactor_le_one d)
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg (α := ℝ) d)
  have h₄ := mul_le_mul_of_nonneg_right (neg_le_abs B) (Nat.cast_nonneg (α := ℝ) d)
  have h₅ := mul_le_mul_of_nonneg_right (neg_le_abs (log (16/27))) (Nat.cast_nonneg (α := ℝ) d)
  have h₆ := le_mul_of_one_le_right hA (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have h₇ := log_le_sub_one_of_pos (show (0:ℝ) < d by positivity)
  have h₈ := mul_nonneg (abs_nonneg (log (16/27))) (Nat.cast_nonneg (α := ℝ) d)
  obtain ⟨hl,hu⟩ := abs_le.mp (he d hd)
  rw [log_div (by positivity) (by positivity),log_pow,mul_assoc (symmetryFactor d),
    log_mul hp.ne' (by positivity),abs_le]
  unfold B at h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hl,hu]

end PachSelection
